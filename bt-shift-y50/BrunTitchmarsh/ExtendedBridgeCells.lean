import BrunTitchmarsh.FiniteBridgeCells
import BrunTitchmarsh.ExtendedRungCertificates

/-! Generated exact logarithm and closed-cell certificates.
The old finite bridge and sixteen adjacent new cells form one interval. -/
namespace BrunTitchmarsh

theorem bridge_log_700000_upper : Real.log (700000 : ℝ) ≤ (134589 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 700000) (k := 19) (N := 12)
    (R := 134589 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_1250000_upper : Real.log (1250000 : ℝ) ≤ (140387 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 1250000) (k := 20) (N := 12)
    (R := 140387 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_2380000_upper : Real.log (2380000 : ℝ) ≤ (146827 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 2380000) (k := 21) (N := 12)
    (R := 146827 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_4400000_upper : Real.log (4400000 : ℝ) ≤ (152972 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 4400000) (k := 22) (N := 12)
    (R := 152972 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_7500000_upper : Real.log (7500000 : ℝ) ≤ (158305 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 7500000) (k := 22) (N := 12)
    (R := 158305 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_10000000_upper : Real.log (10000000 : ℝ) ≤ (161181 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 10000000) (k := 23) (N := 12)
    (R := 161181 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_14500000_upper : Real.log (14500000 : ℝ) ≤ (164897 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 14500000) (k := 23) (N := 12)
    (R := 164897 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_21000000_upper : Real.log (21000000 : ℝ) ≤ (168601 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 21000000) (k := 24) (N := 12)
    (R := 168601 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_33200000_upper : Real.log (33200000 : ℝ) ≤ (173181 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 33200000) (k := 24) (N := 12)
    (R := 173181 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_58000000_upper : Real.log (58000000 : ℝ) ≤ (178760 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 58000000) (k := 25) (N := 12)
    (R := 178760 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_90000000_upper : Real.log (90000000 : ℝ) ≤ (183154 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 90000000) (k := 26) (N := 12)
    (R := 183154 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_133000000_upper : Real.log (133000000 : ℝ) ≤ (187059 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 133000000) (k := 26) (N := 12)
    (R := 187059 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_230000000_upper : Real.log (230000000 : ℝ) ≤ (192536 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 230000000) (k := 27) (N := 12)
    (R := 192536 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_350000000_upper : Real.log (350000000 : ℝ) ≤ (196735 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 350000000) (k := 28) (N := 12)
    (R := 196735 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_480000000_upper : Real.log (480000000 : ℝ) ≤ (199893 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 480000000) (k := 28) (N := 12)
    (R := 199893 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem bridge_log_800000000_upper : Real.log (800000000 : ℝ) ≤ (205002 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 800000000) (k := 29) (N := 12)
    (R := 205002 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem primeCounting_cell_380000_700000 {x y : ℝ}
    (hyl : 380000 ≤ y) (hyu : y ≤ 700000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 380000) (u := 700000)
    (a := rungSlope 1907163839224) (b := rungError 1907163839224 70011655119617 62)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_380000_upper bridge_log_700000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung300 (by linarith)

theorem primeCounting_cell_700000_1250000 {x y : ℝ}
    (hyl : 700000 ≤ y) (hyu : y ≤ 1250000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 700000) (u := 1250000)
    (a := rungSlope 1969412111987) (b := rungError 1969412111987 92396750510767 78)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_700000_upper bridge_log_1250000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung400 (by linarith)

theorem primeCounting_cell_1250000_2380000 {x y : ℝ}
    (hyl : 1250000 ≤ y) (hyu : y ≤ 2380000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 1250000) (u := 2380000)
    (a := rungSlope 2042762282087) (b := rungError 2042762282087 127850139973085 101)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_1250000_upper bridge_log_2380000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung550 (by linarith)

theorem primeCounting_cell_2380000_4400000 {x y : ℝ}
    (hyl : 2380000 ≤ y) (hyu : y ≤ 4400000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 2380000) (u := 4400000)
    (a := rungSlope 2116770257566) (b := rungError 2116770257566 176990431064895 132)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_2380000_upper bridge_log_4400000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung750 (by linarith)

theorem primeCounting_cell_4400000_7500000 {x y : ℝ}
    (hyl : 4400000 ≤ y) (hyu : y ≤ 7500000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 4400000) (u := 7500000)
    (a := rungSlope 2182371653936) (b := rungError 2182371653936 235656997370164 168)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_4400000_upper bridge_log_7500000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1000 (by linarith)

theorem primeCounting_cell_7500000_10000000 {x y : ℝ}
    (hyl : 7500000 ≤ y) (hyu : y ≤ 10000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 7500000) (u := 10000000)
    (a := rungSlope 2225818784838) (b := rungError 2225818784838 284867710861700 196)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_7500000_upper bridge_log_10000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1200 (by linarith)

theorem primeCounting_cell_10000000_14500000 {x y : ℝ}
    (hyl : 10000000 ≤ y) (hyu : y ≤ 14500000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 10000000) (u := 14500000)
    (a := rungSlope 2260901289535) (b := rungError 2260901289535 331743970514421 222)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_10000000_upper bridge_log_14500000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1400 (by linarith)

theorem primeCounting_cell_14500000_21000000 {x y : ℝ}
    (hyl : 14500000 ≤ y) (hyu : y ≤ 21000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 14500000) (u := 21000000)
    (a := rungSlope 2305455458196) (b := rungError 2305455458196 402355372306156 266)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_14500000_upper bridge_log_21000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung1700 (by linarith)

theorem primeCounting_cell_21000000_33200000 {x y : ℝ}
    (hyl : 21000000 ≤ y) (hyu : y ≤ 33200000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 21000000) (u := 33200000)
    (a := rungSlope 2342924201691) (b := rungError 2342924201691 473884390432543 303)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_21000000_upper bridge_log_33200000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung2000 (by linarith)

theorem primeCounting_cell_33200000_58000000 {x y : ℝ}
    (hyl : 33200000 ≤ y) (hyu : y ≤ 58000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 33200000) (u := 58000000)
    (a := rungSlope 2419463010432) (b := rungError 2419463010432 661791223332841 407)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_33200000_upper bridge_log_58000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung2800 (by linarith)

theorem primeCounting_cell_58000000_90000000 {x y : ℝ}
    (hyl : 58000000 ≤ y) (hyu : y ≤ 90000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 58000000) (u := 90000000)
    (a := rungSlope 2470408130091) (b := rungError 2470408130091 826672023923565 489)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_58000000_upper bridge_log_90000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung3500 (by linarith)

theorem primeCounting_cell_90000000_133000000 {x y : ℝ}
    (hyl : 90000000 ≤ y) (hyu : y ≤ 133000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 90000000) (u := 133000000)
    (a := rungSlope 2499793850155) (b := rungError 2499793850155 939586861665669 550)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_90000000_upper bridge_log_133000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung4000 (by linarith)

theorem primeCounting_cell_133000000_230000000 {x y : ℝ}
    (hyl : 133000000 ≤ y) (hyu : y ≤ 230000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 133000000) (u := 230000000)
    (a := rungSlope 2577152985886) (b := rungError 2577152985886 1318105899265503 738)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_133000000_upper bridge_log_230000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung5600 (by linarith)

theorem primeCounting_cell_230000000_350000000 {x y : ℝ}
    (hyl : 230000000 ≤ y) (hyu : y ≤ 350000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 230000000) (u := 350000000)
    (a := rungSlope 2627957317897) (b := rungError 2627957317897 1646400579542740 900)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_230000000_upper bridge_log_350000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung7000 (by linarith)

theorem primeCounting_cell_350000000_480000000 {x y : ℝ}
    (hyl : 350000000 ≤ y) (hyu : y ≤ 480000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 350000000) (u := 480000000)
    (a := rungSlope 2658838281527) (b := rungError 2658838281527 1885157119280621 1007)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_350000000_upper bridge_log_480000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung8000 (by linarith)

theorem primeCounting_cell_480000000_800000000 {x y : ℝ}
    (hyl : 480000000 ≤ y) (hyu : y ≤ 800000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 480000000) (u := 800000000)
    (a := rungSlope 2709906710174) (b := rungError 2709906710174 2357101994976715 1229)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    bridge_log_480000000_upper bridge_log_800000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_extendedRung10000 (by linarith)

theorem primeCounting_finite_bridge_800000000 {x y : ℝ}
    (hyl : 26000 ≤ y) (hyu : y ≤ 800000000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  by_cases h0 : y ≤ 380000
  · exact primeCounting_finite_bridge_380000 hyl h0
  by_cases h1 : y ≤ 700000
  · exact primeCounting_cell_380000_700000 (by linarith) h1
  by_cases h2 : y ≤ 1250000
  · exact primeCounting_cell_700000_1250000 (by linarith) h2
  by_cases h3 : y ≤ 2380000
  · exact primeCounting_cell_1250000_2380000 (by linarith) h3
  by_cases h4 : y ≤ 4400000
  · exact primeCounting_cell_2380000_4400000 (by linarith) h4
  by_cases h5 : y ≤ 7500000
  · exact primeCounting_cell_4400000_7500000 (by linarith) h5
  by_cases h6 : y ≤ 10000000
  · exact primeCounting_cell_7500000_10000000 (by linarith) h6
  by_cases h7 : y ≤ 14500000
  · exact primeCounting_cell_10000000_14500000 (by linarith) h7
  by_cases h8 : y ≤ 21000000
  · exact primeCounting_cell_14500000_21000000 (by linarith) h8
  by_cases h9 : y ≤ 33200000
  · exact primeCounting_cell_21000000_33200000 (by linarith) h9
  by_cases h10 : y ≤ 58000000
  · exact primeCounting_cell_33200000_58000000 (by linarith) h10
  by_cases h11 : y ≤ 90000000
  · exact primeCounting_cell_58000000_90000000 (by linarith) h11
  by_cases h12 : y ≤ 133000000
  · exact primeCounting_cell_90000000_133000000 (by linarith) h12
  by_cases h13 : y ≤ 230000000
  · exact primeCounting_cell_133000000_230000000 (by linarith) h13
  by_cases h14 : y ≤ 350000000
  · exact primeCounting_cell_230000000_350000000 (by linarith) h14
  by_cases h15 : y ≤ 480000000
  · exact primeCounting_cell_350000000_480000000 (by linarith) h15
  exact primeCounting_cell_480000000_800000000 (by linarith) hyu

theorem primeCounting_sub_finite_bridge_800000000 {x y : ℝ}
    (hyl : 26000 ≤ y) (hyu : y ≤ 800000000) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + 121 / 50) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using
    (primeCounting_finite_bridge_800000000 (x := x) hyl hyu)

theorem primeInterval_card_finite_bridge_800000000 {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 26000 ≤ y) (hyu : y ≤ 800000000) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + 121 / 50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_finite_bridge_800000000 hyl hyu

end BrunTitchmarsh
