import W11DirichletMidpointN10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11DirichletMidpointN10Dag.ReductionGate


theorem reduction_gate_ok : W11DirichletMidpointN10Dag.Specs.ReductionGateSpec := by
  intro hleft hright hsplit u hu₀ huₙ
  linarith only [hleft u hu₀, hright u huₙ, hsplit u]

end W11DirichletMidpointN10Dag.ReductionGate
