import BrunTitchmarsh.OriginTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import BrunTitchmarsh.LogUpperCertificate

/-! The global denominator shift and its positivity. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def globalSharpConstant : ℝ := 5 / 2 - Real.log 5

theorem log_five_le_two : Real.log (5 : ℝ) ≤ 2 := by
  have h := logNatUpper_certificate (n := 5) (k := 2) (N := 3) (R := 2)
    (by norm_num) (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h
  exact h

theorem globalSharpConstant_pos : 0 < globalSharpConstant := by
  have h := log_five_le_two
  unfold globalSharpConstant
  linarith

end BrunTitchmarsh
