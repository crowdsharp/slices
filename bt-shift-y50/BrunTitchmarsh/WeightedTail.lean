import BrunTitchmarsh.ReciprocalSquareTail

/-! Partial-sum comparison and reciprocal-square tails. The bounds retain the
real starting point, so no loss from replacing it by its integer floor occurs. -/
namespace BrunTitchmarsh
open Finset

theorem sum_range_mul_by_parts (a w : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ range K, a k * w k) =
      (∑ k ∈ range K, a k) * w K +
        ∑ k ∈ range K, (∑ j ∈ range (k + 1), a j) * (w k - w (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    rw [sum_range_succ]
    ring

/-- Dominating all partial sums dominates sums with nonnegative decreasing weights. -/
theorem sum_range_mul_le_of_prefix_le {a b w : ℕ → ℝ} (K : ℕ)
    (hp : ∀ n, (∑ k ∈ range n, a k) ≤ ∑ k ∈ range n, b k)
    (hw0 : ∀ n, 0 ≤ w n) (hw : ∀ n, w (n + 1) ≤ w n) :
    (∑ k ∈ range K, a k * w k) ≤ ∑ k ∈ range K, b k * w k := by
  rw [sum_range_mul_by_parts a w K, sum_range_mul_by_parts b w K]
  apply add_le_add (mul_le_mul_of_nonneg_right (hp K) (hw0 K))
  exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hp (k + 1)) (sub_nonneg.mpr (hw k)))

theorem reciprocal_square_shift_antitone {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    1 / ((k + 1 + N : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + N : ℕ) : ℝ) ^ 2 := by
  apply one_div_le_one_div_of_le
  · positivity
  · push_cast
    nlinarith [show (0 : ℝ) ≤ k + N by positivity]

theorem reciprocal_square_real_start {x t : ℝ} (ht : 0 < t) (htx : t ≤ x) :
    1 / x + (x - t) / x ^ 2 ≤ 1 / t := by
  have hx : 0 < x := lt_of_lt_of_le ht htx
  apply (le_div_iff₀ ht).mpr
  have hid : (1 / x + (x - t) / x ^ 2) * t = 1 - (x - t) ^ 2 / x ^ 2 := by
    field_simp
    ring
  rw [hid]
  exact sub_le_self _ (by positivity)

/-- An affine upper bound for counts beyond a real cutoff gives its exact
reciprocal-square tail: density/t + discrepancy/t². -/
theorem weighted_reciprocal_square_tail {a : ℕ → ℝ} {N : ℕ} {ρ D t : ℝ}
    (ht : 0 < t) (htN : t ≤ (N + 1 : ℕ)) (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hp : ∀ K : ℕ, 1 ≤ K → (∑ k ∈ range K, a k) ≤ ρ * ((K + N : ℕ) - t) + D)
    (hs : Summable (fun k : ℕ => a k / ((k + (N + 1) : ℕ) : ℝ) ^ 2)) :
    (∑' k : ℕ, a k / ((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤ ρ / t + D / t ^ 2 := by
  let b : ℕ → ℝ := fun k => if k = 0 then ρ * ((N + 1 : ℕ) - t) + D else ρ
  have hbp (K : ℕ) : (∑ k ∈ range K, a k) ≤ ∑ k ∈ range K, b k := by
    cases K with
    | zero => simp
    | succ K =>
      rw [sum_range_succ' b]
      have hb : (∑ k ∈ range K, b (k + 1)) = (K : ℝ) * ρ := by simp [b]
      rw [hb]
      have h := hp (K + 1) (by omega)
      dsimp [b]
      push_cast at h ⊢
      linarith
  apply hs.tsum_le_of_sum_range_le
  intro K
  have hcomp := sum_range_mul_le_of_prefix_le (w := fun k : ℕ =>
    1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2) K hbp (fun _ => by positivity)
      (fun k => reciprocal_square_shift_antitone (by omega : 1 ≤ N + 1) k)
  simp only [mul_one_div] at hcomp
  apply hcomp.trans
  cases K with
  | zero => simp only [sum_range_zero]; positivity
  | succ K =>
    rw [sum_range_succ']
    have hb : (∑ k ∈ range K, b (k + 1) / ((k + 1 + (N + 1) : ℕ) : ℝ) ^ 2) =
        ρ * (∑ k ∈ range K, 1 / ((k + ((N + 1) + 1) : ℕ) : ℝ) ^ 2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      simp [b, Nat.add_assoc, mul_one_div]
      ring
    rw [hb]
    have hx : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have htail := (sum_inv_sq_shift_le (by omega : 1 ≤ N + 1) K).trans
      (sub_le_self _ (by positivity))
    have hi : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / t ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos ht) (by nlinarith)
    calc
      _ ≤ ρ * (1 / ((N + 1 : ℕ) : ℝ)) + (ρ * ((N + 1 : ℕ) - t) + D) /
          ((N + 1 : ℕ) : ℝ) ^ 2 := by
        simpa [b] using add_le_add_right (mul_le_mul_of_nonneg_left htail hρ)
          ((ρ * ((N + 1 : ℕ) - t) + D) / ((N + 1 : ℕ) : ℝ) ^ 2)
      _ = ρ * (1 / ((N + 1 : ℕ) : ℝ) + (((N + 1 : ℕ) : ℝ) - t) /
          ((N + 1 : ℕ) : ℝ) ^ 2) + D * (1 / ((N + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ρ * (1 / t) + D * (1 / t ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (reciprocal_square_real_start ht htN) hρ)
          (mul_le_mul_of_nonneg_left hi hD)
      _ = _ := by ring

end BrunTitchmarsh
