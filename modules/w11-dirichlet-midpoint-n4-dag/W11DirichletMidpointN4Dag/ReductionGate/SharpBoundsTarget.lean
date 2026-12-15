import W11DirichletMidpointN4Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11DirichletMidpointN4Dag.ReductionGate


theorem reduction_gate_ok : W11DirichletMidpointN4Dag.Specs.ReductionGateSpec := by
  intro hleft hright hsplit u hu₀ huₙ
  linarith only [hleft u hu₀, hright u huₙ, hsplit u]

end W11DirichletMidpointN4Dag.ReductionGate
