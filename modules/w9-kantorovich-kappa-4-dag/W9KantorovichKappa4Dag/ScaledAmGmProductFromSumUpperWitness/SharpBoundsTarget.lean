import W9KantorovichKappa4Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9KantorovichKappa4Dag.ScaledAmGmProductFromSumUpperWitness

theorem scaled_amgm_prod_ok : Specs.ScaledAmGmProductFromSumUpperWitnessSpec := by
  intro A B W hA hB _ hsum
  have hnonneg : 0 ≤ A + (4 : ℝ) * B := by linarith only [hA, hB]
  have hsq : (A + (4 : ℝ) * B) ^ 2 ≤ ((5 : ℝ) * W) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsum 2
  nlinarith only [hsq, sq_nonneg (A - (4 : ℝ) * B)]

#print axioms scaled_amgm_prod_ok
end W9KantorovichKappa4Dag.ScaledAmGmProductFromSumUpperWitness
