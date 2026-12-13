import ThreeMols10Dag.Specs

open scoped Classical

namespace ThreeMols10Dag.NormalizedThreeMols10Gate


theorem normalized_three_mols10_gate_ok : ThreeMols10Dag.Specs.NormalizedThreeMols10GateSpec := by
  intro _ _ _ h
  obtain ⟨A, B, D, _, hA, hB, hD, hAB, hAD, hBD⟩ := h
  exact ⟨A, B, D, hA, hB, hD, hAB, hAD, hBD⟩

end ThreeMols10Dag.NormalizedThreeMols10Gate
