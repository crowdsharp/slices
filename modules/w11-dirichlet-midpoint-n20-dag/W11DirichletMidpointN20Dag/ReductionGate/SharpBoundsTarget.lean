import W11DirichletMidpointN20Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11DirichletMidpointN20Dag.ReductionGate


theorem reduction_gate_ok : W11DirichletMidpointN20Dag.Specs.ReductionGateSpec := by
  intro hleft hright hsplit u hu₀ huₙ
  linarith only [hleft u hu₀, hright u huₙ, hsplit u]

end W11DirichletMidpointN20Dag.ReductionGate
