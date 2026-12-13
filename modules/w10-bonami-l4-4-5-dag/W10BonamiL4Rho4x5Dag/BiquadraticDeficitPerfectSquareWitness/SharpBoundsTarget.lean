import W10BonamiL4Rho4x5Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho4x5Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho4x5Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (2048 / 1519 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (4 / 5 : ℝ) ^ 2) * (X * Y) + (4 / 5 : ℝ) ^ 4 * Y ^ 2)
  have he : (2048 / 1519 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (4 / 5 : ℝ) ^ 2) * (X * Y) + (4 / 5 : ℝ) ^ 4 * Y ^ 2) =
      ((23 / 25 : ℝ) * X - (944 / 625 : ℝ) * Y) ^ 2 / (1519 / 625 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho4x5Dag.BiquadraticDeficitPerfectSquareWitness
