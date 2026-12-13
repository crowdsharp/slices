import W10BonamiL4Rho9x10Dag.Specs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10BonamiL4Rho9x10Dag.BiquadraticDeficitPerfectSquareWitness


theorem biquad_sq_deficit_ok : W10BonamiL4Rho9x10Dag.Specs.BiquadraticDeficitPerfectSquareWitnessSpec := by
  intro X Y
  change 0 ≤ (52488 / 32039 : ℝ) * (X + Y) ^ 2 -
    (X ^ 2 + (6 * (9 / 10 : ℝ) ^ 2) * (X * Y) + (9 / 10 : ℝ) ^ 4 * Y ^ 2)
  have he : (52488 / 32039 : ℝ) * (X + Y) ^ 2 -
      (X ^ 2 + (6 * (9 / 10 : ℝ) ^ 2) * (X * Y) + (9 / 10 : ℝ) ^ 4 * Y ^ 2) =
      ((143 / 100 : ℝ) * X - (17739 / 10000 : ℝ) * Y) ^ 2 / (32039 / 10000 : ℝ) := by ring
  rw [he]
  exact div_nonneg (sq_nonneg _) (by norm_num)

end W10BonamiL4Rho9x10Dag.BiquadraticDeficitPerfectSquareWitness
