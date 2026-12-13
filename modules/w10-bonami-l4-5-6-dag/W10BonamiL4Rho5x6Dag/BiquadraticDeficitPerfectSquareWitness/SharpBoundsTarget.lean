import W10BonamiL4Rho5x6Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho5x6Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho5x6Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (5000 / 3479 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (5 / 6 : ℝ) ^ 2) * (X * Y) + (5 / 6 : ℝ) ^ 4 * Y ^ 2)
  have he : (5000 / 3479 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (5 / 6 : ℝ) ^ 2) * (X * Y) + (5 / 6 : ℝ) ^ 4 * Y ^ 2) =
      ((39 / 36 : ℝ) * X - (2075 / 1296 : ℝ) * Y) ^ 2 / (3479 / 1296 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho5x6Dag.BiquadraticDeficitPerfectSquareWitness
