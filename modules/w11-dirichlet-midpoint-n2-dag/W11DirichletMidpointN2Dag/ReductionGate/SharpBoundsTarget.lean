import W11DirichletMidpointN2Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11DirichletMidpointN2Dag.ReductionGate


theorem reduction_gate_ok : W11DirichletMidpointN2Dag.Specs.ReductionGateSpec := by
  intro hleft hright hsplit u hu₀ huₙ
  linarith only [hleft u hu₀, hright u huₙ, hsplit u]

end W11DirichletMidpointN2Dag.ReductionGate
