import W12ZModEnergyN12Dag.Specs

open scoped Classical

namespace W12ZModEnergyN12Dag.ReductionGate


theorem reduction_gate_ok : W12ZModEnergyN12Dag.Specs.ReductionGateSpec := by
  intro hzero hoff hmono f hnonneg hmass hpeak
  exact (hmono _ (hzero f hnonneg hmass hpeak)).trans (hoff f hmass)

end W12ZModEnergyN12Dag.ReductionGate
