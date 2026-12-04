import BrunTitchmarsh.DeletionPrimeEnvelopes
import BrunTitchmarsh.FiniteBridgeCells

/-! Closed real-length cells, with the full small-prime/origin allowance retained. -/
namespace BrunTitchmarsh

theorem moderate_log_200_upper : Real.log (200 : ℝ) ≤ (52984 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 200) (k := 7) (N := 12)
    (R := 52984 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem moderate_log_1500_upper : Real.log (1500 : ℝ) ≤ (73133 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 1500) (k := 10) (N := 12)
    (R := 73133 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem moderate_log_5000_upper : Real.log (5000 : ℝ) ≤ (85172 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 5000) (k := 12) (N := 12)
    (R := 85172 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem moderate_log_10000_upper : Real.log (10000 : ℝ) ≤ (92104 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 10000) (k := 13) (N := 12)
    (R := 92104 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem moderate_log_14000_upper : Real.log (14000 : ℝ) ≤ (95469 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 14000) (k := 13) (N := 12)
    (R := 95469 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem moderate_log_20000_upper : Real.log (20000 : ℝ) ≤ (99035 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 20000) (k := 14) (N := 12)
    (R := 99035 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem primeCounting_24225_cell_200_1500 {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 200 ≤ y) (hyu : y ≤ 1500) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 200) (u := 1500)
    (a := (192 / 1001 : ℝ)) (b := (13108 / 1001 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hyl hyu
    (by norm_num) (by linarith)
    moderate_log_200_upper moderate_log_1500_upper (by norm_num) (by norm_num)
  exact primeCounting_wheel30030_all_origins hx (by linarith)

theorem primeCounting_24225_cell_1500_5000 {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 1500 ≤ y) (hyu : y ≤ 5000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 1500) (u := 5000)
    (a := (55296 / 323323 : ℝ)) (b := (36416 / 1001 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hyl hyu
    (by norm_num) (by linarith)
    moderate_log_1500_upper moderate_log_5000_upper (by norm_num) (by norm_num)
  exact primeCounting_deletion19_all_origins hx (by linarith)

theorem primeCounting_24225_cell_5000_10000 {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 5000 ≤ y) (hyu : y ≤ 10000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 5000) (u := 10000)
    (a := (110592 / 676039 : ℝ)) (b := (65825 / 1001 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hyl hyu
    (by norm_num) (by linarith)
    moderate_log_5000_upper moderate_log_10000_upper (by norm_num) (by norm_num)
  exact primeCounting_deletion23_all_origins hx (by linarith)

theorem primeCounting_24225_cell_10000_14000 {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 10000 ≤ y) (hyu : y ≤ 14000) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 969 / 400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 10000) (u := 14000)
    (a := (442368 / 2800733 : ℝ)) (b := (123642 / 1001 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hyl hyu
    (by norm_num) (by linarith)
    moderate_log_10000_upper moderate_log_14000_upper (by norm_num) (by norm_num)
  exact primeCounting_deletion29_all_origins hx (by linarith)

end BrunTitchmarsh
