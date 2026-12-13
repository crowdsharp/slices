import W9KantorovichKappa11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9KantorovichKappa11Dag.ScaledAmGmProductFromSumUpperWitness


theorem scaled_amgm_prod_ok : W9KantorovichKappa11Dag.Specs.ScaledAmGmProductFromSumUpperWitnessSpec := by
  intro A B W hA hB _ h
  have hsum : 0 ≤ A + (11 : ℝ) * B := add_nonneg hA (mul_nonneg (by norm_num) hB)
  have hsquare := pow_le_pow_left₀ hsum h 2
  nlinarith only [hsquare, sq_nonneg (A - (11 : ℝ) * B)]

end W9KantorovichKappa11Dag.ScaledAmGmProductFromSumUpperWitness
