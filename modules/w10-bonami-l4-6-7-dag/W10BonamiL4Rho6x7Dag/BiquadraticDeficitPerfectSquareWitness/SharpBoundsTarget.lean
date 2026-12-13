import W10BonamiL4Rho6x7Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho6x7Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho6x7Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (10368 / 6887 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (6 / 7 : ℝ) ^ 2) * (X * Y) + (6 / 7 : ℝ) ^ 4 * Y ^ 2)
  have he : (10368 / 6887 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (6 / 7 : ℝ) ^ 2) * (X * Y) + (6 / 7 : ℝ) ^ 4 * Y ^ 2) =
      ((59 / 49 : ℝ) * X - (3996 / 2401 : ℝ) * Y) ^ 2 / (6887 / 2401 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho6x7Dag.BiquadraticDeficitPerfectSquareWitness
