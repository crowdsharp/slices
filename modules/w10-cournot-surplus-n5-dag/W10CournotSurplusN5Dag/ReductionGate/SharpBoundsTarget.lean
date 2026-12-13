import W10CournotSurplusN5Dag.Specs

namespace W10CournotSurplusN5Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro quadraticMean envelope reduce q
  exact (reduce q (quadraticMean q)).trans (envelope _)

#print axioms reduction_gate_ok
end W10CournotSurplusN5Dag.ReductionGate
