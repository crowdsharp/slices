import W9KantorovichKappa10Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W9KantorovichKappa10Dag.ReductionGate


theorem reduction_gate_ok : W9KantorovichKappa10Dag.Specs.ReductionGateSpec := by
  intro secant aggregate product n w x h
  have hw (i : Fin n) : 0 ≤ w i := (h i).1
  have hx (i : Fin n) : 0 ≤ x i := zero_le_one.trans (h i).2.1
  exact product _ _ _
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx i)))
    (Finset.sum_nonneg (fun i _ => div_nonneg (hw i) (hx i)))
    (Finset.sum_nonneg (fun i _ => hw i))
    (aggregate n w x hw (fun i => secant (x i) (h i).2.1 (h i).2.2))

end W9KantorovichKappa10Dag.ReductionGate
