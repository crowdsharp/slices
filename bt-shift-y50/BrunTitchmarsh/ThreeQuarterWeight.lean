import BrunTitchmarsh.ConvolutionSummability
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Elementary three-quarter-power weights for absolute logarithmic convergence. -/
namespace BrunTitchmarsh

noncomputable def threeQuarterDenom (n : ℕ) : ℝ :=
  Real.sqrt n * Real.sqrt (Real.sqrt n)

theorem threeQuarterDenom_zero : threeQuarterDenom 0 = 0 := by simp [threeQuarterDenom]
theorem threeQuarterDenom_one : threeQuarterDenom 1 = 1 := by simp [threeQuarterDenom]
theorem threeQuarterDenom_nonneg (n : ℕ) : 0 ≤ threeQuarterDenom n := by
  unfold threeQuarterDenom
  positivity
theorem threeQuarterDenom_pos {n : ℕ} (hn : 0 < n) : 0 < threeQuarterDenom n := by
  unfold threeQuarterDenom
  positivity

theorem threeQuarterDenom_mul (m n : ℕ) :
    threeQuarterDenom (m * n) = threeQuarterDenom m * threeQuarterDenom n := by
  simp only [threeQuarterDenom, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m),
    Real.sqrt_mul (Real.sqrt_nonneg (m : ℝ))]
  ring

theorem threeQuarterDenom_sq (n : ℕ) :
    threeQuarterDenom (n ^ 2) = (n : ℝ) * Real.sqrt n := by
  simp only [threeQuarterDenom, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)]

theorem threeQuarterDenom_mul_root (n : ℕ) :
    threeQuarterDenom n * Real.sqrt (Real.sqrt n) = (n : ℝ) := by
  rw [threeQuarterDenom, mul_assoc, ← pow_two, Real.sq_sqrt (Real.sqrt_nonneg _),
    ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem fourthRoot_ge_one {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.sqrt (Real.sqrt n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.sqrt_le_sqrt hn'
  have h' := Real.sqrt_le_sqrt h
  simpa using h'

theorem log_nat_le_four_root {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ≤ 4 * Real.sqrt (Real.sqrt n) := by
  have hr : 0 < Real.sqrt (Real.sqrt n) := by positivity
  have h := Real.log_le_sub_one_of_pos hr
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (Nat.cast_nonneg n)] at h
  linarith

theorem one_add_log_div_le_threeQuarter {n : ℕ} (hn : 1 ≤ n) :
    (1 + Real.log n) / (n : ℝ) ≤ 5 / threeQuarterDenom n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD : 0 < threeQuarterDenom n := threeQuarterDenom_pos (by omega)
  apply (div_le_div_iff₀ hn0 hD).mpr
  have hlog : 1 + Real.log n ≤ 5 * Real.sqrt (Real.sqrt n) := by
    linarith [log_nat_le_four_root hn, fourthRoot_ge_one hn]
  have h := mul_le_mul_of_nonneg_right hlog hD.le
  nlinarith [threeQuarterDenom_mul_root n]

theorem one_div_le_threeQuarter {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ≤ 1 / threeQuarterDenom n := by
  apply one_div_le_one_div_of_le (threeQuarterDenom_pos (by omega))
  have h := mul_le_mul_of_nonneg_left (fourthRoot_ge_one hn) (threeQuarterDenom_nonneg n)
  simpa only [mul_one, threeQuarterDenom_mul_root] using h

end BrunTitchmarsh
