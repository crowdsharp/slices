import W9RiccatiLqrP11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W9RiccatiLqrP11Dag.StageCostDominatesTelescopedDropAdapter


theorem stage_cost_sum_ok : W9RiccatiLqrP11Dag.Specs.StageCostDominatesTelescopedDropAdapterSpec := by
  intro T x u h
  exact Finset.sum_le_sum (fun t _ => h t)

end W9RiccatiLqrP11Dag.StageCostDominatesTelescopedDropAdapter
