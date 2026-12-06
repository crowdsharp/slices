import BrunTitchmarsh.RealLevelSieve
import BrunTitchmarsh.Asymptotic210Parameters

/-! Uniform numerical input bounds on the infinite analytic window W≥10^8. -/
namespace BrunTitchmarsh

theorem sqrt_ge_10000 {W : ℝ} (hW : 100000000 ≤ W) : 10000 ≤ Real.sqrt W := by
  have h := Real.sqrt_le_sqrt hW
  rwa [show (100000000 : ℝ) = 10000 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h

theorem normalizedJ_infinite_window {W : ℝ} (hW : 100000000 ≤ W) :
    Real.log W + 26427 / 10000 ≤ normalizedJ W := by
  have h := jSum_210_normalized_lower (X := W) (by linarith)
  have hs := sqrt_ge_10000 hW
  have he : (609 / 32 : ℝ) / Real.sqrt W ≤ (609 / 320000 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt W)).mpr
    linarith
  change Real.log W + 132233 / 50000 - (609 / 32 : ℝ) / Real.sqrt W ≤ normalizedJ W at h
  linarith

theorem normalizedUpsilon_infinite_window {W : ℝ} (hW : 100000000 ≤ W) :
    normalizedUpsilon W ≤ (103173 / 100000 : ℝ) * W := by
  have hW0 : 0 ≤ W := by linarith
  have h := (abs_le.mp (upsilonSum_210_error_certified hW0)).2
  have hs := sqrt_ge_10000 hW
  have hsq := Real.sq_sqrt hW0
  have hroot : 10000 * Real.sqrt W ≤ W := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg W) (show 0 ≤ Real.sqrt W - 10000 by linarith)]
  have hr := mul_le_mul_of_nonneg_right upsilonDensity_210_ratio_bounds.2 hW0
  unfold normalizedUpsilon
  norm_num at hr
  nlinarith

theorem infinite_window_denominator_pos {W : ℝ} (hW : 100000000 ≤ W) :
    0 < Real.log W + 26427 / 10000 := by
  have := Real.log_nonneg (show 1 ≤ W by linarith)
  linarith

theorem primeCounting_infinite_window_envelope {W x y : ℝ} (hW : 100000000 ≤ W)
    (hx : W ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / (Real.log W + 26427 / 10000) +
      (129 / 40 : ℝ) * W^2 / (Real.log W + 26427 / 10000)^2 := by
  have h := primeCounting_analytic_transfer (by linarith : 7 ≤ W) hx hy
    (infinite_window_denominator_pos hW) (normalizedJ_infinite_window hW)
    (normalizedUpsilon_infinite_window hW)
  apply h.trans
  apply add_le_add_right
  have hn : 0 ≤ W^2 / (Real.log W + 26427 / 10000)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = ((106 / 35 : ℝ) * (103173 / 100000)^2) *
        (W^2 / (Real.log W + 26427 / 10000)^2) := by
          rw [div_pow]
          ring
    _ ≤ (129 / 40 : ℝ) * (W^2 / (Real.log W + 26427 / 10000)^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) hn
    _ = _ := by ring

end BrunTitchmarsh
