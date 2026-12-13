import W9RiccatiLqrP8Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W9RiccatiLqrP8Dag.StageCostDominatesTelescopedDropAdapter

theorem stage_cost_sum_ok : Specs.StageCostDominatesTelescopedDropAdapterSpec := by
  intro T x u h
  exact Finset.sum_le_sum (fun t _ => h t)

#print axioms stage_cost_sum_ok
end W9RiccatiLqrP8Dag.StageCostDominatesTelescopedDropAdapter
