import W9RiccatiLqrP3Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W9RiccatiLqrP3Dag.StageCostDominatesTelescopedDropAdapter

theorem stage_cost_sum_ok : Specs.StageCostDominatesTelescopedDropAdapterSpec := by
  intro T x u h
  exact Finset.sum_le_sum (fun t _ => h t)

#print axioms stage_cost_sum_ok
end W9RiccatiLqrP3Dag.StageCostDominatesTelescopedDropAdapter
