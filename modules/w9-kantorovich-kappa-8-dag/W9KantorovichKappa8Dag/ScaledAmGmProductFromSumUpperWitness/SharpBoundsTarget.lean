import W9KantorovichKappa8Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9KantorovichKappa8Dag.ScaledAmGmProductFromSumUpperWitness

theorem scaled_amgm_prod_ok : Specs.ScaledAmGmProductFromSumUpperWitnessSpec := by
  intro A B W hA hB _ hsum
  have hnonneg : 0 ≤ A + (8 : ℝ) * B := by linarith only [hA, hB]
  have hsq : (A + (8 : ℝ) * B) ^ 2 ≤ ((9 : ℝ) * W) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsum 2
  nlinarith only [hsq, sq_nonneg (A - (8 : ℝ) * B)]

#print axioms scaled_amgm_prod_ok
end W9KantorovichKappa8Dag.ScaledAmGmProductFromSumUpperWitness
