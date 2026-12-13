import WallSunSunDag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace WallSunSunDag.PrimeThreeLinearDivisibilityWitness


theorem p3_fib4_linear_div_ok : WallSunSunDag.Specs.PrimeThreeLinearDivisibilityWitnessSpec := by
  change 3 ∣ 3 ∧ ¬ (9 ∣ (3 : ℕ))
  norm_num

end WallSunSunDag.PrimeThreeLinearDivisibilityWitness
