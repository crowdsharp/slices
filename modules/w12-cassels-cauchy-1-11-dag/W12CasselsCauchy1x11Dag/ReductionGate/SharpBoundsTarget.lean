import W12CasselsCauchy1x11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W12CasselsCauchy1x11Dag.ReductionGate


theorem reduction_gate_ok : W12CasselsCauchy1x11Dag.Specs.ReductionGateSpec := by
  intro hpoint hsum hprod n w x y hcone
  have hw (i : Fin n) := (hcone i).1
  have henv := hsum n w x y hw
    (fun i => hpoint _ _ (hcone i).2.2.1 (hcone i).2.2.2)
  exact hprod _ _ _
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (x i)))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (y i)))
    henv

end W12CasselsCauchy1x11Dag.ReductionGate
