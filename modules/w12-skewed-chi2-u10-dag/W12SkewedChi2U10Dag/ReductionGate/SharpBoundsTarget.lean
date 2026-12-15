import W12SkewedChi2U10Dag.Specs

open scoped Classical

namespace W12SkewedChi2U10Dag.ReductionGate


theorem reduction_gate_ok : W12SkewedChi2U10Dag.Specs.ReductionGateSpec := by
  intro hrec hpoint hsum n p q hpos _ _
  exact hsum n p q (fun i => hpoint _ _ (hrec _ _ (hpos i).1 (hpos i).2))

end W12SkewedChi2U10Dag.ReductionGate
