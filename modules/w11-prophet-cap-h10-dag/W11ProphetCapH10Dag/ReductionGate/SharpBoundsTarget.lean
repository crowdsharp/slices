import W11ProphetCapH10Dag.Specs

open scoped Classical

namespace W11ProphetCapH10Dag.ReductionGate


theorem reduction_gate_ok : W11ProphetCapH10Dag.Specs.ReductionGateSpec := by
  intro hθ heq hle
  obtain ⟨h₀, h₁⟩ := hθ
  exact ⟨_, h₀, h₁, fun a _ _ => hle _ _ (heq a)⟩

end W11ProphetCapH10Dag.ReductionGate
