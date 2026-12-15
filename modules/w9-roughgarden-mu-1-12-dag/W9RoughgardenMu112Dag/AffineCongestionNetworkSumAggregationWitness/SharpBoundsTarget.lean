import W9RoughgardenMu112Dag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W9RoughgardenMu112Dag.AffineCongestionNetworkSumAggregationWitness


theorem network_sum_agg_ok : W9RoughgardenMu112Dag.Specs.AffineCongestionNetworkSumAggregationWitnessSpec := by
  intro m a b x y hq hl
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  nlinarith only [hq e, hl e]

end W9RoughgardenMu112Dag.AffineCongestionNetworkSumAggregationWitness
