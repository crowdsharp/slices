import W10CournotSurplusN3Dag.Specs

open scoped Classical

namespace W10CournotSurplusN3Dag.ReductionGate


theorem reduction_gate_ok : W10CournotSurplusN3Dag.Specs.ReductionGateSpec := by
  intro hmean henv hreduce q
  exact (hreduce q (hmean q)).trans (henv _)

end W10CournotSurplusN3Dag.ReductionGate
