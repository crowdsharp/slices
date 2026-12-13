import W12ZModEnergyN10Dag.Specs

open scoped Classical

namespace W12ZModEnergyN10Dag.ReductionGate


theorem reduction_gate_ok : W12ZModEnergyN10Dag.Specs.ReductionGateSpec := by
  intro hzero hoff hmono f hnonneg hmass hpeak
  exact (hmono _ (hzero f hnonneg hmass hpeak)).trans (hoff f hmass)

end W12ZModEnergyN10Dag.ReductionGate
