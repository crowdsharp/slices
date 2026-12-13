import W9RiccatiLqrP6Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W9RiccatiLqrP6Dag.StageCostDominatesTelescopedDropAdapter


theorem stage_cost_sum_ok : W9RiccatiLqrP6Dag.Specs.StageCostDominatesTelescopedDropAdapterSpec := by
  intro T x u h
  exact Finset.sum_le_sum (fun t _ => h t)

end W9RiccatiLqrP6Dag.StageCostDominatesTelescopedDropAdapter
