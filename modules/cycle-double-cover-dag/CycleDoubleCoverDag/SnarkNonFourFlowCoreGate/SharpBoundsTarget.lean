import CycleDoubleCoverDag.Specs

namespace CycleDoubleCoverDag.SnarkNonFourFlowCoreGate

open Specs

theorem snark_non_four_flow_cdc_gate_ok : SnarkNonFourFlowCoreGateSpec := by
  intro _ hxor hjaeger hcore n m u v hloop hcyc
  change HasCycleDoubleCover n m u v
  by_cases h : ∃ f₁ f₂ : Fin m → Bool, IsEulerianSubgraph n m u v f₁ ∧
      IsEulerianSubgraph n m u v f₂ ∧ ∀ e : Fin m, f₁ e = true ∨ f₂ e = true
  · obtain ⟨f₁, f₂, h₁, h₂, hcover⟩ := h
    exact hjaeger hxor n m u v f₁ f₂ hloop h₁ h₂ hcover
  · exact hcore n m u v hloop hcyc h

#print axioms snark_non_four_flow_cdc_gate_ok

end CycleDoubleCoverDag.SnarkNonFourFlowCoreGate
