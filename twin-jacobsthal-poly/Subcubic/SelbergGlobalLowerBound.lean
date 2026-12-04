import Subcubic.SelbergTailBound
import Subcubic.SelbergFiniteBounds

/-! Lemma 4.5 for every real cutoff, including its square-root consequences.
No asymptotic wheel or numerical lower-bound premise is assumed. -/
namespace Subcubic

theorem selberg_lower_303 {W : ℝ} (hW : 19 ≤ W) :
    (303/100:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  by_cases hhi : W ≤ 3722
  · exact finite_selberg_303 hW hhi
  · exact selberg_tail_303 (by linarith)

theorem selberg_lower_287 {W : ℝ} (hW : 9 ≤ W) :
    (287/100:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  by_cases hhi : W ≤ 19
  · exact finite_selberg_287_small hW hhi
  · have h := selberg_lower_303 (by linarith : 19 ≤ W)
    linarith

theorem selberg_sqrt_lower_287 {D : ℝ} (hD : 81 ≤ D) :
    Real.log D+(287/100:ℝ) < 4*oddSelbergDenominator (Real.sqrt D) := by
  have hD0 : 0 < D := by linarith
  have hr : 9 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hD0.le).mpr (by nlinarith)
  have h := selberg_lower_287 hr
  rw [Real.log_sqrt hD0.le] at h
  linarith

theorem selberg_sqrt_lower_303 {D : ℝ} (hD : 361 ≤ D) :
    Real.log D+(303/100:ℝ) < 4*oddSelbergDenominator (Real.sqrt D) := by
  have hD0 : 0 < D := by linarith
  have hr : 19 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hD0.le).mpr (by nlinarith)
  have h := selberg_lower_303 hr
  rw [Real.log_sqrt hD0.le] at h
  linarith

end Subcubic
