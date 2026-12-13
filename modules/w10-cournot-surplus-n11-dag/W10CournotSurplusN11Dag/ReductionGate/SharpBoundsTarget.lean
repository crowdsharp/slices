import W10CournotSurplusN11Dag.Specs

open scoped Classical

namespace W10CournotSurplusN11Dag.ReductionGate


theorem reduction_gate_ok : W10CournotSurplusN11Dag.Specs.ReductionGateSpec := by
  intro hmean henv hreduce q
  exact (hreduce q (hmean q)).trans (henv _)

end W10CournotSurplusN11Dag.ReductionGate
