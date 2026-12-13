import W10DiazMetcalfSlope1x11Dag.Specs

namespace W10DiazMetcalfSlope1x11Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro pointwise split aggregate n u v h
  rw [← split n u v]
  exact aggregate n u v fun i => pointwise _ _ (h i).2.1 (h i).2.2

#print axioms reduction_gate_ok
end W10DiazMetcalfSlope1x11Dag.ReductionGate
