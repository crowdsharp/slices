import W9RiccatiLqrP10Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W9RiccatiLqrP10Dag.StageCostDominatesTelescopedDropAdapter


theorem stage_cost_sum_ok : W9RiccatiLqrP10Dag.Specs.StageCostDominatesTelescopedDropAdapterSpec := by
  intro T x u h
  exact Finset.sum_le_sum (fun t _ => h t)

end W9RiccatiLqrP10Dag.StageCostDominatesTelescopedDropAdapter
