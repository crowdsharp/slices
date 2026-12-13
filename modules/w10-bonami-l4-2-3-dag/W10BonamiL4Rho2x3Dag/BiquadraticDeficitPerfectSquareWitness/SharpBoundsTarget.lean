import W10BonamiL4Rho2x3Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho2x3Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho2x3Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (128 / 119 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (2 / 3 : ℝ) ^ 2) * (X * Y) + (2 / 3 : ℝ) ^ 4 * Y ^ 2)
  have he : (128 / 119 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (2 / 3 : ℝ) ^ 2) * (X * Y) + (2 / 3 : ℝ) ^ 4 * Y ^ 2) =
      ((1 / 3 : ℝ) * X - (92 / 81 : ℝ) * Y) ^ 2 / (119 / 81 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho2x3Dag.BiquadraticDeficitPerfectSquareWitness
