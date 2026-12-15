import NeymanPearsonUmpDag.Specs

namespace NeymanPearsonUmpDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro _ lagrange slack Ω inst p0 p1 star φ k hk hφ hstar hupper hlower hsize
  exact slack k _ _ _ _ hk hsize (lagrange p0 p1 star φ k hφ hstar hupper hlower)

#print axioms reduction_gate_ok
end NeymanPearsonUmpDag.ReductionGate
