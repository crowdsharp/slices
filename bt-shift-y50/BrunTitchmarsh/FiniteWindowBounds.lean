import BrunTitchmarsh.InfiniteWindowBounds

/-! Uniform inputs for the entire bounded range 5e6≤W≤1e8. -/
namespace BrunTitchmarsh

theorem sqrt_ge_2236 {W : ℝ} (hW : 5000000 ≤ W) : 2236 ≤ Real.sqrt W := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem normalizedJ_finite_window {W : ℝ} (hW : 5000000 ≤ W) :
    Real.log W + 26361 / 10000 ≤ normalizedJ W := by
  have h := jSum_210_normalized_lower (X := W) (by linarith)
  have hs := sqrt_ge_2236 hW
  have he : (609 / 32 : ℝ) / Real.sqrt W ≤ (609 / 71552 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt W)).mpr
    linarith
  change Real.log W + 132233 / 50000 - (609 / 32 : ℝ) / Real.sqrt W ≤ normalizedJ W at h
  linarith

theorem normalizedUpsilon_finite_window {W : ℝ} (hW : 5000000 ≤ W) :
    normalizedUpsilon W ≤ (51677 / 50000 : ℝ) * W := by
  have hW0 : 0 ≤ W := by linarith
  have h := (abs_le.mp (upsilonSum_210_error_certified hW0)).2
  have hs := sqrt_ge_2236 hW
  have hsq := Real.sq_sqrt hW0
  have hroot : 2236 * Real.sqrt W ≤ W := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg W) (show 0 ≤ Real.sqrt W - 2236 by linarith)]
  have hr := mul_le_mul_of_nonneg_right upsilonDensity_210_ratio_bounds.2 hW0
  unfold normalizedUpsilon
  norm_num at hr
  nlinarith

theorem finite_window_denominator_pos {W : ℝ} (hW : 5000000 ≤ W) :
    0 < Real.log W + 26361 / 10000 := by
  have := Real.log_nonneg (show 1 ≤ W by linarith)
  linarith

theorem finite_window_denominator_cap {W : ℝ} (hW : 5000000 ≤ W)
    (hW' : W ≤ 100000000) : 2 * (Real.log W + 26361 / 10000) + 1 ≤ 44 := by
  have hlog : Real.log W ≤ Real.log ((2 : ℝ)^27) :=
    Real.log_le_log (by linarith) (by norm_num; linarith)
  rw [Real.log_pow] at hlog
  have ht := log_two_upper
  norm_num at hlog
  linarith

theorem primeCounting_finite_window_envelope {W x y : ℝ} (hW : 5000000 ≤ W)
    (hx : W ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / (Real.log W + 26361 / 10000) +
      (81 / 25 : ℝ) * W^2 / (Real.log W + 26361 / 10000)^2 := by
  have h := primeCounting_analytic_transfer (by linarith : 7 ≤ W) hx hy
    (finite_window_denominator_pos hW) (normalizedJ_finite_window hW)
    (normalizedUpsilon_finite_window hW)
  apply h.trans
  apply add_le_add_right
  have hn : 0 ≤ W^2 / (Real.log W + 26361 / 10000)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = ((106 / 35 : ℝ) * (51677 / 50000)^2) *
        (W^2 / (Real.log W + 26361 / 10000)^2) := by
          rw [div_pow]
          ring
    _ ≤ (81 / 25 : ℝ) * (W^2 / (Real.log W + 26361 / 10000)^2) :=
      mul_le_mul_of_nonneg_right (by norm_num) hn
    _ = _ := by ring

end BrunTitchmarsh
