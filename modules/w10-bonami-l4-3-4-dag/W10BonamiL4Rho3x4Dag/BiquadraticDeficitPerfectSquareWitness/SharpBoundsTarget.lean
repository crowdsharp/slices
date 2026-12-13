import W10BonamiL4Rho3x4Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho3x4Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho3x4Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (648 / 527 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (3 / 4 : ℝ) ^ 2) * (X * Y) + (3 / 4 : ℝ) ^ 4 * Y ^ 2)
  have he : (648 / 527 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (3 / 4 : ℝ) ^ 2) * (X * Y) + (3 / 4 : ℝ) ^ 4 * Y ^ 2) =
      ((11 / 16 : ℝ) * X - (351 / 256 : ℝ) * Y) ^ 2 / (527 / 256 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho3x4Dag.BiquadraticDeficitPerfectSquareWitness
