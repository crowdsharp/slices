import W9RoughgardenMu113Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace W9RoughgardenMu113Dag.AffineCongestionNetworkSumAggregationWitness

theorem network_sum_agg_ok : Specs.AffineCongestionNetworkSumAggregationWitnessSpec := by
  intro m a b x y quad linear
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [quad i, linear i]

#print axioms network_sum_agg_ok
end W9RoughgardenMu113Dag.AffineCongestionNetworkSumAggregationWitness
