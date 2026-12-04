import BrunTitchmarsh.Eta210Certified

/-! Numerical bounds for the manuscript's wheel-210 asymptotic parameter.
These evaluate the parameter; the limiting prime-counting theorem is separate. -/
namespace BrunTitchmarsh

theorem upsilonDensity_210_ratio_bounds :
    0 < upsilonDensity 210 / (8 / 35 : ℝ) ∧
      upsilonDensity 210 / (8 / 35 : ℝ) ≤ (1289 / 1250 : ℝ) := by
  rw [upsilonDensity_210]
  have hp := Real.pi_pos
  have hlo := Real.pi_gt_d4
  have heq : (756 / (325 * Real.pi ^ 2)) / (8 / 35 : ℝ) =
      1323 / (130 * Real.pi ^ 2) := by ring
  rw [heq]
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 130 * Real.pi ^ 2)).mpr
    nlinarith

end BrunTitchmarsh
