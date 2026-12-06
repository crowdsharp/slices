import BrunTitchmarsh.ThreeHalvesTail
import BrunTitchmarsh.WheelSquareTail

/-! A numerical tail bound using complete 210-residue blocks. -/
namespace BrunTitchmarsh
open Finset

theorem sum_range_blocks (f : ℕ → ℝ) (Q K : ℕ) :
    (∑ i ∈ range (Q * K), f i) = ∑ k ∈ range K, ∑ r ∈ range Q, f (Q * k + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem indicator_div_mul_sqrt_summable (M : ℕ) :
    Summable (fun n : ℕ => (unitIndicator M n : ℝ) / ((n : ℝ) * Real.sqrt n)) := by
  apply Summable.of_nonneg_of_le
    (fun n => div_nonneg (by exact_mod_cast indicator_nonneg M n) (by positivity))
    _ summable_inv_mul_sqrt
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast indicator_le_one M n) (by positivity)

theorem wheel210_weighted_block (k : ℕ) :
    (∑ r ∈ range 210, (unitIndicator 210 (210 * k + r + 2101) : ℝ) /
      (((210 * k + r + 2101 : ℕ) : ℝ) * Real.sqrt (210 * k + r + 2101 : ℕ))) ≤
      (48 / (210 * Real.sqrt 210)) * (1 / (((k + 10 : ℕ) : ℝ) * Real.sqrt (k + 10 : ℕ))) := by
  have hcount : (∑ r ∈ range 210, (unitIndicator 210 (210 * k + r + 2101) : ℝ)) = 48 := by
    have h := block_add_period 210 (210 * k + 2100) 0
    simp only [block, sum_range_zero, zero_add, mass_210] at h
    have hr := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at hr
    convert hr using 1
    apply sum_congr rfl
    intro r _
    rw [show 210 * k + r + 2101 = 210 * k + 2100 + r + 1 by omega]
  calc
    _ ≤ ∑ r ∈ range 210, (unitIndicator 210 (210 * k + r + 2101) : ℝ) *
        (1 / (((210 * (k + 10) : ℕ) : ℝ) * Real.sqrt (210 * (k + 10) : ℕ))) := by
      apply sum_le_sum
      intro r _
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left
        (inv_mul_sqrt_antitone (by positivity) (by exact_mod_cast (show 210 * (k + 10) ≤ 210 * k + r + 2101 by omega)))
        (by exact_mod_cast indicator_nonneg 210 _)
    _ = _ := by
      rw [← sum_mul, hcount]
      push_cast
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 210)]
      field_simp <;> ring

/-- A coprime reciprocal-three-halves tail, using 48 residues per block. -/
theorem wheel210_three_halves_tail :
    (∑' k : ℕ, (unitIndicator 210 (k + 2101) : ℝ) /
      (((k + 2101 : ℕ) : ℝ) * Real.sqrt (k + 2101 : ℕ))) ≤ (8 / 735 : ℝ) := by
  let f : ℕ → ℝ := fun k => (unitIndicator 210 (k + 2101) : ℝ) /
    (((k + 2101 : ℕ) : ℝ) * Real.sqrt (k + 2101 : ℕ))
  have hs := (indicator_div_mul_sqrt_summable 210).comp_injective
    (i := fun k : ℕ => k + 2101) (fun _ _ h => Nat.add_right_cancel h)
  have hf : ∀ k, 0 ≤ f k := fun k =>
    div_nonneg (by exact_mod_cast indicator_nonneg 210 _) (by positivity)
  apply hs.tsum_le_of_sum_range_le
  intro K
  change (∑ k ∈ range K, f k) ≤ _
  calc
    _ ≤ ∑ k ∈ range (210 * (K + 1)), f k :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => hf k)
    _ = ∑ k ∈ range (K + 1), ∑ r ∈ range 210, f (210 * k + r) := sum_range_blocks f _ _
    _ ≤ ∑ k ∈ range (K + 1), (48 / (210 * Real.sqrt 210)) *
        (1 / (((k + 10 : ℕ) : ℝ) * Real.sqrt (k + 10 : ℕ))) :=
      sum_le_sum (fun k _ => wheel210_weighted_block k)
    _ = (48 / (210 * Real.sqrt 210)) *
        (∑ k ∈ range (K + 1), 1 / (((k + 10 : ℕ) : ℝ) * Real.sqrt (k + 10 : ℕ))) := (mul_sum _ _ _).symm
    _ ≤ (48 / (210 * Real.sqrt 210)) * (2 / 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := (summable_inv_mul_sqrt.comp_injective
        (i := fun k : ℕ => k + 10) (fun _ _ h => Nat.add_right_cancel h)).sum_le_tsum
          (range (K + 1)) (fun _ _ => by dsimp only [Function.comp_def]; positivity)
      have ht := inv_mul_sqrt_tail_le (by norm_num : 1 ≤ 9)
      have h9 : Real.sqrt (9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at ht
      rw [h9] at ht
      exact h.trans ht

    _ ≤ _ := by
      have hr : (14 : ℝ) ≤ Real.sqrt 210 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hpos : 0 < Real.sqrt (210 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      have hh : (48 : ℝ) / (210 * Real.sqrt 210) ≤ 48 / (210 * 14) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      have := mul_le_mul_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 2 / 3)
      norm_num at this ⊢
      exact this

/-- Beyond 2100, each local increment has a simple rational majorant. -/
theorem convolution_local_factor_le_21_10 {n : ℕ} (hn : 2100 < n) :
    2 / (((n : ℝ) - 1) * (Real.sqrt n - 1)) ≤
      (21 / 10 : ℝ) / ((n : ℝ) * Real.sqrt n) := by
  have hn' : (2100 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  have hr0 := Real.sqrt_nonneg (n : ℝ)
  have hr : (40 : ℝ) ≤ Real.sqrt n := by nlinarith
  have h1 : (99 / 100 : ℝ) * n ≤ n - 1 := by linarith
  have h2 : (39 / 40 : ℝ) * Real.sqrt n ≤ Real.sqrt n - 1 := by linarith
  have hm := mul_le_mul h1 h2 (by positivity) (by linarith : (0 : ℝ) ≤ n - 1)
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))).mpr
  nlinarith

end BrunTitchmarsh
