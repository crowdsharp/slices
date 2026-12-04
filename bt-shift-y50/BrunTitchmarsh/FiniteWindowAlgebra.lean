import BrunTitchmarsh.OptimizedDenominator

/-! The reciprocal improvement needed on bounded analytic windows. -/
namespace BrunTitchmarsh

theorem optimized_shift_identity {t : ℝ} (ht : t + 1 ≠ 0) :
    t^2 / (t + 1) = t - 1 + 1 / (t + 1) := by
  field_simp
  ring

theorem optimized_denominator_with_bonus {P y L D : ℝ} (hy : 0 ≤ y)
    (hL : 0 < L) (hD : 0 < D)
    (hLD : D ≤ 2 * L - 1 + 1 / (2 * L + 1))
    (hP : P ≤ y / L + y / (2 * L^2)) : P ≤ 2 * y / D := by
  have ht : 0 < 2 * L + 1 := by linarith
  have hprod : (2 * L + 1) * D ≤ 4 * L^2 := by
    rw [← optimized_shift_identity (ne_of_gt ht)] at hLD
    have h := (le_div_iff₀ ht).mp hLD
    nlinarith
  apply hP.trans
  apply (le_div_iff₀ hD).mpr
  have hid : (y / L + y / (2 * L^2)) * D = y * ((2 * L + 1) * D) / (2 * L^2) := by
    field_simp
    ring
  rw [hid]
  apply (div_le_iff₀ (by positivity : 0 < 2 * L^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hprod hy]

theorem optimized_denominator_with_cap {P y L D H : ℝ} (hy : 0 ≤ y)
    (hL : 0 < L) (hD : 0 < D) (hcap : 2 * L + 1 ≤ H)
    (hLD : D + 1 ≤ 2 * L + 1 / H)
    (hP : P ≤ y / L + y / (2 * L^2)) : P ≤ 2 * y / D := by
  apply optimized_denominator_with_bonus hy hL hD _ hP
  have hi : 1 / H ≤ 1 / (2 * L + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hcap
  linarith

theorem log_648_upper : Real.log (162 / 25 : ℝ) ≤ (1168 / 625 : ℝ) := by
  have hs := (logSeries_bounds (q := 31 / 131) (by norm_num) (by norm_num) 12).2
  norm_num at hs
  have heq : Real.log (162 / 25 : ℝ) = 2 * Real.log 2 + Real.log (81 / 50 : ℝ) := by
    have h4 := Real.log_pow (2 : ℝ) 2
    norm_num at h4
    rw [← h4, ← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  have hrat : (2 : ℚ) * (693147180560 / 1000000000000) +
      logSeries (31 / 131) 12 + logSeriesError (31 / 131) 12 ≤ 1168 / 625 := by
    norm_num [logSeries, logSeriesError, Finset.sum_range_succ]
  have hr := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hr
  have ht := log_two_upper
  rw [heq]
  linarith

end BrunTitchmarsh
