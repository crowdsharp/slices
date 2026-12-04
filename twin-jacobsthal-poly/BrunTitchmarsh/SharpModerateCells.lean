import BrunTitchmarsh.WheelPrimeEnvelope
import BrunTitchmarsh.FiniteBridgeCells

/-! Three continuous cells give a uniform +1.31 bound on 50≤y≤26000. -/
namespace BrunTitchmarsh

theorem sharp_log_50_upper : Real.log (50 : ℝ) ≤ (39121 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 50) (k := 5) (N := 6)
    (R := 39121 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem sharp_log_500_upper : Real.log (500 : ℝ) ≤ (62147 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 500) (k := 8) (N := 6)
    (R := 62147 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem sharp_log_8000_upper : Real.log (8000 : ℝ) ≤ (89872 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 8000) (k := 12) (N := 6)
    (R := 89872 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem primeCounting_sharp_cell_50_500 {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 50 ≤ y) (hyu : y ≤ 500) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 131 / 100) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 50) (u := 500)
    (a := (8 / 35 : ℝ)) (b := (246 / 35 : ℝ))
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    sharp_log_50_upper sharp_log_500_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_wheel210_all_origins hx (by linarith)

theorem primeCounting_sharp_cell_500_8000 {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 500 ≤ y) (hyu : y ≤ 8000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 131 / 100) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 500) (u := 8000)
    (a := (192 / 1001 : ℝ)) (b := (13108 / 1001 : ℝ))
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    sharp_log_500_upper sharp_log_8000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_wheel30030_all_origins hx (by linarith)

theorem primeCounting_sharp_cell_8000_26000 {x y : ℝ}
    (hyl : 8000 ≤ y) (hyu : y ≤ 26000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 131 / 100) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 8000) (u := 26000)
    (a := rungSlope 1582507815766) (b := rungError 1582507815766 17165015631552 19)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    sharp_log_8000_upper bridge_log_26000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_rung70 (by linarith)

theorem primeCounting_sharp_moderate {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 ≤ y) (hyu : y ≤ 26000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 131 / 100) := by
  by_cases h500 : y ≤ 500
  · exact primeCounting_sharp_cell_50_500 hx hy h500
  by_cases h8000 : y ≤ 8000
  · exact primeCounting_sharp_cell_500_8000 hx (by linarith) h8000
  exact primeCounting_sharp_cell_8000_26000 (by linarith) hyu

end BrunTitchmarsh
