import W9KantorovichKappa5Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W9KantorovichKappa5Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro secant aggregation amgm n w x h
  have hx (i : Fin n) : 0 ≤ x i := zero_le_one.trans (h i).2.1
  refine amgm _ _ _ ?_ ?_ ?_ ?_
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (hx i)
  · exact Finset.sum_nonneg fun i _ => div_nonneg (h i).1 (hx i)
  · exact Finset.sum_nonneg fun i _ => (h i).1
  · exact aggregation n w x (fun i => (h i).1) (fun i => secant _ (h i).2.1 (h i).2.2)

#print axioms reduction_gate_ok
end W9KantorovichKappa5Dag.ReductionGate
