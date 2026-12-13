import W10BonamiL4Rho7x8Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho7x8Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho7x8Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (19208 / 12319 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (7 / 8 : ℝ) ^ 2) * (X * Y) + (7 / 8 : ℝ) ^ 4 * Y ^ 2)
  have he : (19208 / 12319 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (7 / 8 : ℝ) ^ 2) * (X * Y) + (7 / 8 : ℝ) ^ 4 * Y ^ 2) =
      ((83 / 64 : ℝ) * X - (7007 / 4096 : ℝ) * Y) ^ 2 / (12319 / 4096 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho7x8Dag.BiquadraticDeficitPerfectSquareWitness
