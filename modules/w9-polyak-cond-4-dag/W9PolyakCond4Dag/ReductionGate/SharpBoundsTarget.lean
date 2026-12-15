import W9PolyakCond4Dag.Specs

namespace W9PolyakCond4Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro expansion _ cancellation d u v h
  rw [expansion d u v]
  exact cancellation _ _ _ h

#print axioms reduction_gate_ok
end W9PolyakCond4Dag.ReductionGate
