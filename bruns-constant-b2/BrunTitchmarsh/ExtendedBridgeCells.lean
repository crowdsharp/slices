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

end BrunTitchmarsh
