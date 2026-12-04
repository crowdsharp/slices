import TwinJacobsthal.Pass126FiniteAbel
import TwinJacobsthal.Pass102DPWindows

/-! Exact real semantics of the stored integer Abel cost, including its
ceiling division, endpoint variation, and 8e-6 error scale. -/
namespace TwinJacobsthal.Pass126
open scoped BigOperators
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 2500000

theorem stored_error_scale : (eps : ℝ) / (H : ℝ) = 1 / 125000 := by
  norm_num [eps, H]

theorem ceil_div_majorizes (N d : ℕ) (hd : 0 < d) : N ≤ d * ((N + d - 1) / d) := by
  have he := Nat.div_add_mod (N + d - 1) d
  have hr := Nat.mod_lt (N + d - 1) hd
  omega

theorem roundedCost_scaled_majorizes (w mass variation : ℕ → ℕ) (i j boundary : ℕ)
    (hi : 0 < i) :
    125001 * (mass j - mass i + j^2 * boundary * H +
      eps * (w i + w (j - 1) + (variation (j - 1) - variation i))) ≤
      125000 * (i^2 * H * roundedCost w mass variation i j boundary) := by
  let total := mass j - mass i + j^2 * boundary * H +
    eps * (w i + w (j - 1) + (variation (j - 1) - variation i))
  let den := 125000 * i^2 * H
  have hd : 0 < den := by dsimp [den, H]; positivity
  have hc := ceil_div_majorizes (125001 * total) den hd
  change 125001 * total ≤ den * roundedCost w mass variation i j boundary at hc
  dsimp only [den] at hc
  simpa only [total, mul_assoc] using hc

theorem roundedCost_majorizes (w mass variation : ℕ → ℕ) (i j boundary : ℕ)
    (hi : 0 < i) :
    mass j - mass i + j^2 * boundary * H +
      eps * (w i + w (j - 1) + (variation (j - 1) - variation i)) ≤
      i^2 * H * roundedCost w mass variation i j boundary := by
  have hh := roundedCost_scaled_majorizes w mass variation i j boundary hi
  have hm := (Nat.mul_le_mul_right _ (by decide : 125000 ≤ 125001)).trans hh
  exact (mul_le_mul_left (by norm_num : (0 : ℕ) < 125000)).mp hm

theorem windowSum_cast (f : ℕ → ℕ) (a n : ℕ) :
    (windowSum f a n : ℝ) = ∑ k ∈ Finset.range n, (f (a + k) : ℝ) := by
  induction n with
  | zero => simp [windowSum]
  | succ n ih => simp [windowSum, Finset.sum_range_succ, ih]

theorem distance_cast (a b : ℕ) : (distance a b : ℝ) = |(b : ℝ) - (a : ℝ)| := by
  rcases le_total a b with h | h
  · rw [distance, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [distance, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring

theorem stored_variation_eq (w mass variation : ℕ → ℕ) (a n : ℕ)
    (hend : a + n < 32768)
    (h : ∀ k < n, prefixStep w mass variation (a + k) = true) :
    variationCost (fun k => (w (a + k) : ℝ)) n =
      ((w a + w (a + n) + (variation (a + n) - variation a) : ℕ) : ℝ) := by
  have hv := variation_from_steps w mass variation a n hend h
  rw [hv, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_add, windowSum_cast]
  simp only [variationCost, Nat.add_zero,
    abs_of_nonneg (Nat.cast_nonneg (w a) : (0 : ℝ) ≤ w a),
    abs_of_nonneg (Nat.cast_nonneg (w (a + n)) : (0 : ℝ) ≤ w (a + n))]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [distance_cast]
  rw [show a + (k + 1) = a + k + 1 by omega]
  exact abs_sub_comm _ _

theorem stored_mass_eq (w mass variation : ℕ → ℕ) (a n : ℕ)
    (h : ∀ k < n, prefixStep w mass variation (a + k) = true) :
    ((mass (a + n) - mass a : ℕ) : ℝ) =
      ∑ k ∈ Finset.range n, (w (a + k) : ℝ) * (logStep (a + k) : ℝ) := by
  rw [window_from_steps w mass variation a n h, Nat.add_sub_cancel_left, windowSum_cast]
  simp only [Nat.cast_mul]

theorem weighted_cost_transfer_scaled (w mass variation : ℕ → ℕ)
    (a n boundary : ℕ) (ha : 0 < a) (hend : a + n + 1 ≤ 32768)
    (hp : ∀ k < n + 1, prefixStep w mass variation (a + k) = true)
    (A B : ℕ → ℝ) (c : ℝ)
    (he : ∀ k ≤ n + 1, |A k - B k - c| ≤ 1 / 125000)
    (hB : ∀ k ≤ n, B (k + 1) - B k ≤ (logStep (a + k) : ℝ) / H) :
    (125001 : ℝ) * ((∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) * (A (k + 1) - A k)) +
      (a + n + 1 : ℕ)^2 * (boundary : ℝ)) ≤
      125000 * ((a : ℝ)^2 * roundedCost w mass variation a (a + n + 1) boundary) := by
  have hab := cumulative_weighted_upper (fun k => (w (a + k) : ℝ)) A B n c (1 / 125000) he
  have hs : (∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) * (B (k + 1) - B k)) ≤
      ((mass (a + n + 1) - mass a : ℕ) : ℝ) / H := by
    rw [show a + n + 1 = a + (n + 1) by omega, stored_mass_eq w mass variation a (n + 1) hp,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hh := mul_le_mul_of_nonneg_left (hB k (by have := Finset.mem_range.mp hk; omega))
      (Nat.cast_nonneg (w (a + k)) : (0 : ℝ) ≤ w (a + k))
    simpa only [div_eq_mul_inv, mul_assoc] using hh
  rw [stored_variation_eq w mass variation a n (by omega) (fun k hk => hp k (by omega)),
    ← stored_error_scale] at hab
  have hb : (125001 : ℝ) * ((mass (a + n + 1) - mass a + (a + n + 1)^2 * boundary * H +
      eps * (w a + w (a + n + 1 - 1) + (variation (a + n + 1 - 1) - variation a)) : ℕ) : ℝ) ≤
      125000 * ((a : ℝ)^2 * H * roundedCost w mass variation a (a + n + 1) boundary) := by
    exact_mod_cast roundedCost_scaled_majorizes w mass variation a (a + n + 1) boundary ha
  rw [show a + n + 1 - 1 = a + n by omega] at hb
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hb
  norm_num only [H, eps, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hab hs hb ⊢
  linarith

theorem weighted_cost_transfer (w mass variation : ℕ → ℕ)
    (a n boundary : ℕ) (ha : 0 < a) (hend : a + n + 1 ≤ 32768)
    (hp : ∀ k < n + 1, prefixStep w mass variation (a + k) = true)
    (A B : ℕ → ℝ) (c : ℝ)
    (he : ∀ k ≤ n + 1, |A k - B k - c| ≤ 1 / 125000)
    (hB : ∀ k ≤ n, B (k + 1) - B k ≤ (logStep (a + k) : ℝ) / H) :
    (∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) * (A (k + 1) - A k)) +
      (a + n + 1 : ℕ)^2 * (boundary : ℝ) ≤
      (a : ℝ)^2 * roundedCost w mass variation a (a + n + 1) boundary := by
  have hab := cumulative_weighted_upper (fun k => (w (a + k) : ℝ)) A B n c (1 / 125000) he
  have hs : (∑ k ∈ Finset.range (n + 1), (w (a + k) : ℝ) * (B (k + 1) - B k)) ≤
      ((mass (a + n + 1) - mass a : ℕ) : ℝ) / H := by
    rw [show a + n + 1 = a + (n + 1) by omega, stored_mass_eq w mass variation a (n + 1) hp,
      div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hh := mul_le_mul_of_nonneg_left (hB k (by have := Finset.mem_range.mp hk; omega))
      (Nat.cast_nonneg (w (a + k)) : (0 : ℝ) ≤ w (a + k))
    simpa only [div_eq_mul_inv, mul_assoc] using hh
  rw [stored_variation_eq w mass variation a n (by omega) (fun k hk => hp k (by omega)),
    ← stored_error_scale] at hab
  have hb : ((mass (a + n + 1) - mass a + (a + n + 1)^2 * boundary * H +
      eps * (w a + w (a + n + 1 - 1) + (variation (a + n + 1 - 1) - variation a)) : ℕ) : ℝ) ≤
      (a : ℝ)^2 * H * roundedCost w mass variation a (a + n + 1) boundary := by
    exact_mod_cast roundedCost_majorizes w mass variation a (a + n + 1) boundary ha
  rw [show a + n + 1 - 1 = a + n by omega] at hb
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hb
  norm_num only [H, eps, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hab hs hb ⊢
  linarith

end
end TwinJacobsthal.Pass126
