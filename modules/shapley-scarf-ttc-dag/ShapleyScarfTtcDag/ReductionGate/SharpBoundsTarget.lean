import ShapleyScarfTtcDag.Specs

namespace ShapleyScarfTtcDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro existsCore uniqueCore n rk hn
  obtain ⟨σ, hσ⟩ := existsCore n rk hn
  exact ⟨σ, hσ, fun τ hτ => uniqueCore n rk τ σ hn hτ hσ⟩

#print axioms reduction_gate_ok
end ShapleyScarfTtcDag.ReductionGate
