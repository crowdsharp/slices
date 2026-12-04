import BrunTitchmarsh.LogSeriesBounds

/-! Exact algebra turning the optimized sieve envelope into a logarithmic denominator. -/
namespace BrunTitchmarsh

theorem optimized_denominator_bound {P y L D : ℝ} (hy : 0 ≤ y) (hD : 0 < D)
    (hLD : D + 1 ≤ 2 * L) (hP : P ≤ y / L + y / (2 * L^2)) :
    P ≤ 2 * y / D := by
  have hL : 0 < L := by linarith
  apply hP.trans
  apply (le_div_iff₀ hD).mpr
  have hid : (y / L + y / (2 * L^2)) * D = y * ((2 * L + 1) * D) / (2 * L^2) := by
    field_simp
    ring
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < 2 * L^2)).mpr
  have hprod : (2 * L + 1) * D ≤ 4 * L^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * L + 1 by linarith) (show 0 ≤ 2 * L - 1 - D by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hprod hy]

theorem log_645_upper : Real.log (129 / 20 : ℝ) ≤ (18641 / 10000 : ℝ) := by
  have hs := (logSeries_bounds (q := 49 / 209) (by norm_num) (by norm_num) 12).2
  norm_num at hs
  have heq : Real.log (129 / 20 : ℝ) = 2 * Real.log 2 + Real.log (129 / 80 : ℝ) := by
    have h4 := Real.log_pow (2 : ℝ) 2
    norm_num at h4
    rw [← h4, ← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  have hrat : (2 : ℚ) * (693147180560 / 1000000000000) +
      logSeries (49 / 209) 12 + logSeriesError (49 / 209) 12 ≤ 18641 / 10000 := by
    norm_num [logSeries, logSeriesError, Finset.sum_range_succ]
  have hr := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hr
  have ht := log_two_upper
  rw [heq]
  linarith

end BrunTitchmarsh
