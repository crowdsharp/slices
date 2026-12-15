import W12ZModEnergyN9Dag.Specs

namespace W12ZModEnergyN9Dag.ReductionGate

theorem reduction_gate_ok : W12ZModEnergyN9Dag.Specs.ReductionGateSpec := by
  intro hzero hoff hmono f hnonnegative hmass hlarge
  exact (hmono _ (hzero f hnonnegative hmass hlarge)).trans (hoff f hmass)

#print axioms reduction_gate_ok

end W12ZModEnergyN9Dag.ReductionGate
