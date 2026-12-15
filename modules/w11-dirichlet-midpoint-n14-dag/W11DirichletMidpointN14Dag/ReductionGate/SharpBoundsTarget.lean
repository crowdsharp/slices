import W11DirichletMidpointN14Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11DirichletMidpointN14Dag.ReductionGate


theorem reduction_gate_ok : W11DirichletMidpointN14Dag.Specs.ReductionGateSpec := by
  intro hleft hright hsplit u hu₀ huₙ
  linarith only [hleft u hu₀, hright u huₙ, hsplit u]

end W11DirichletMidpointN14Dag.ReductionGate
