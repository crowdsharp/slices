import BrunTitchmarsh.JArithmetic
import BrunTitchmarsh.JWeightAnalysis
import BrunTitchmarsh.Upsilon210Certified

/-! A fully proved linear asymptotic for the weighted count behind J. -/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem jConvolution_summand_eq_zero {M : ℕ} {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∉ Icc 1 ⌊W⌋₊) :
    jWeight M d * squarefreeCount M (W / d) = 0 := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hdf : ⌊W⌋₊ < d := by simpa [mem_Icc, hd1] using hd
    have hWd : W < (d : ℝ) := (Nat.floor_lt hW).mp hdf
    have hdiv : W / (d : ℝ) < 1 := (div_lt_one (by positivity)).mpr hWd
    rw [squarefreeCount_eq_zero hdiv, mul_zero]

theorem jCount_eq_tsum (M : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    jCount M W = ∑' d : ℕ, jWeight M d * squarefreeCount M (W / d) := by
  rw [tsum_eq_sum (s := Icc 1 ⌊W⌋₊) (fun d hd => jConvolution_summand_eq_zero hW hd)]
  exact jCount_convolution M W

/-- The convolution tail is included in this bound. It requires only the stated
squarefree envelope and the weighted absolute convergence, not an extra tail hypothesis. -/
theorem jCount_error_bound {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    (hv : Summable (fun d : ℕ => |jWeight M d| / Real.sqrt d))
    {W : ℝ} (hW : 0 ≤ W) :
    |jCount M W - A * W * (∑' d : ℕ, jWeight M d / d)| ≤
      max κ A * Real.sqrt W * (∑' d : ℕ, |jWeight M d| / Real.sqrt d) := by
  let v := jWeight M
  have hF : Summable (fun d : ℕ => v d * squarefreeCount M (W / d)) :=
    summable_of_ne_finset_zero (s := Icc 1 ⌊W⌋₊)
      (fun d hd => jConvolution_summand_eq_zero hW hd)
  have hG := (summable_div_of_summable_div_sqrt v hv).mul_left (A * W)
  have hB := hv.mul_left (max κ A * Real.sqrt W)
  have hb : ∀ d : ℕ,
      ‖v d * squarefreeCount M (W / d) - A * W * (v d / d)‖ ≤
        max κ A * Real.sqrt W * (|v d| / Real.sqrt d) := by
    intro d
    rw [Real.norm_eq_abs]
    have hid : v d * squarefreeCount M (W / d) - A * W * (v d / d) =
        v d * (squarefreeCount M (W / d) - A * (W / d)) := by ring
    rw [hid, abs_mul]
    calc
      _ ≤ |v d| * (max κ A * Real.sqrt (W / d)) :=
        mul_le_mul_of_nonneg_left
          (squarefreeCount_error_all hA hQ (div_nonneg hW (Nat.cast_nonneg d))) (abs_nonneg _)
      _ = _ := by rw [Real.sqrt_div hW]; ring
  have h := tsum_of_norm_bounded hB.hasSum hb
  rw [Real.norm_eq_abs, hF.tsum_sub hG, ← jCount_eq_tsum M hW] at h
  simpa only [tsum_mul_left, v] using h


theorem jCount_error_density {M : ℕ} (hM : M ≠ 0) {κ : ℝ}
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - squarefreeDensity M * X| ≤ κ * Real.sqrt X)
    {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X - density M * X| ≤
      max κ (squarefreeDensity M) * Real.sqrt X * convolutionHalfMass M := by
  have h := jCount_error_bound (squarefreeDensity_nonneg M) hQ (jWeight_abs_summable M) hX
  have hm : squarefreeDensity M * X * (∑' d : ℕ, jWeight M d / d) = density M * X := by
    rw [← squarefreeDensity_mul_jMean hM]
    ring
  rw [hm] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left (jWeight_halfMass_le M)
  exact mul_nonneg ((squarefreeDensity_nonneg M).trans (le_max_right _ _)) (Real.sqrt_nonneg X)

theorem jCount_210_error {X : ℝ} (hX : 0 ≤ X) :
    |jCount 210 X - (8 / 35 : ℝ) * X| ≤ (11949 / 10000 : ℝ) * Real.sqrt X := by
  have h := jCount_error_density (by norm_num : 210 ≠ 0)
    (fun _ hX => squarefreeCount_210_error_optimal hX) hX
  rw [max_eq_left (by linarith [squarefreeDensity_210_bounds.2]), density_210] at h
  have hκ : 0 ≤ 1 - squarefreeDensity 210 := by linarith [squarefreeDensity_210_bounds.2]
  calc
    _ ≤ (1 - squarefreeDensity 210) * Real.sqrt X * convolutionHalfMass 210 := h
    _ ≤ (1 - squarefreeDensity 210) * Real.sqrt X * (175 / 114) :=
      mul_le_mul_of_nonneg_left convolutionHalfMass_210_le (mul_nonneg hκ (Real.sqrt_nonneg X))
    _ ≤ (19459 / 25000 : ℝ) * Real.sqrt X * (175 / 114) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right squarefree_210_kappa_lt.le (Real.sqrt_nonneg X)) (by norm_num)
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg X]

end BrunTitchmarsh
