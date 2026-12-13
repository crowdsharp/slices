import W10BonamiL4Rho7x9Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho7x9Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho7x9Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (4802 / 3713 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (7 / 9 : ℝ) ^ 2) * (X * Y) + (7 / 9 : ℝ) ^ 4 * Y ^ 2)
  have he : (4802 / 3713 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (7 / 9 : ℝ) ^ 2) * (X * Y) + (7 / 9 : ℝ) ^ 4 * Y ^ 2) =
      ((22 / 27 : ℝ) * X - (9506 / 6561 : ℝ) * Y) ^ 2 / (14852 / 6561 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho7x9Dag.BiquadraticDeficitPerfectSquareWitness
