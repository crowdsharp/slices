import W10BonamiL4Rho5x7Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho5x7Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho5x7Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (1250 / 1081 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (5 / 7 : ℝ) ^ 2) * (X * Y) + (5 / 7 : ℝ) ^ 4 * Y ^ 2)
  have he : (1250 / 1081 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (5 / 7 : ℝ) ^ 2) * (X * Y) + (5 / 7 : ℝ) ^ 4 * Y ^ 2) =
      ((26 / 49 : ℝ) * X - (3050 / 2401 : ℝ) * Y) ^ 2 / (4324 / 2401 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho5x7Dag.BiquadraticDeficitPerfectSquareWitness
