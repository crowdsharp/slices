import BrunTitchmarsh.RealLevelSieve
import BrunTitchmarsh.Asymptotic210Parameters

/-! Coarser uniform inputs already sufficient for both sharp constants. -/
namespace BrunTitchmarsh

theorem sqrt_ge_100 {W : ℝ} (hW : 10000 ≤ W) : 100 ≤ Real.sqrt W := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem normalizedJ_sharp_window {W : ℝ} (hW : 10000 ≤ W) :
    Real.log W + 49 / 20 ≤ normalizedJ W := by
  have h := jSum_210_normalized_lower (X := W) (by linarith)
  have hs := sqrt_ge_100 hW
  have he : (609 / 32 : ℝ) / Real.sqrt W ≤ 609 / 3200 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt W)).mpr
    linarith
  change Real.log W + 132233 / 50000 - (609 / 32 : ℝ) / Real.sqrt W ≤ normalizedJ W at h
  linarith

theorem normalizedUpsilon_sharp_window {W : ℝ} (hW : 10000 ≤ W) :
    normalizedUpsilon W ≤ (109 / 100 : ℝ) * W := by
  have hW0 : 0 ≤ W := by linarith
  have h := (abs_le.mp (upsilonSum_210_error_certified hW0)).2
  have hs := sqrt_ge_100 hW
  have hsq := Real.sq_sqrt hW0
  have hroot : 100 * Real.sqrt W ≤ W := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg W) (show 0 ≤ Real.sqrt W - 100 by linarith)]
  have hr := mul_le_mul_of_nonneg_right upsilonDensity_210_ratio_bounds.2 hW0
  unfold normalizedUpsilon
  norm_num at hr
  nlinarith

theorem sharp_window_denominator_pos {W : ℝ} (hW : 10000 ≤ W) :
    0 < Real.log W + 49 / 20 := by
  have := Real.log_nonneg (show 1 ≤ W by linarith)
  linarith

theorem primeCounting_sharp_window_envelope {W x y : ℝ} (hW : 10000 ≤ W)
    (hx : W ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / (Real.log W + 49 / 20) +
      4 * W^2 / (Real.log W + 49 / 20)^2 := by
  have h := primeCounting_analytic_transfer (by linarith : 7 ≤ W) hx hy
    (sharp_window_denominator_pos hW) (normalizedJ_sharp_window hW)
    (normalizedUpsilon_sharp_window hW)
  apply h.trans
  apply add_le_add_left
  have hn : 0 ≤ W^2 / (Real.log W + 49 / 20)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = ((106 / 35 : ℝ) * (109 / 100)^2) *
        (W^2 / (Real.log W + 49 / 20)^2) := by rw [div_pow]; ring
    _ ≤ 4 * (W^2 / (Real.log W + 49 / 20)^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) hn
    _ = _ := by ring

end BrunTitchmarsh
