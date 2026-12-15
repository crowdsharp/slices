import RieselMinimumDag.Specs

open scoped Classical

namespace RieselMinimumDag.RemainingCandidates47To509201RieselGate


theorem k47_to_509201_riesel_gate_ok : RieselMinimumDag.Specs.RemainingCandidates47To509201RieselGateSpec := by
  intro hcover hsmall hmid hlarge
  refine ⟨hcover, ?_⟩
  intro k hk hk1 hkmax
  by_cases h₁ : k ≤ 19
  · exact hsmall k hk hk1 h₁
  · by_cases h₂ : k ≤ 45
    · exact hmid k hk (by omega) h₂
    · exact hlarge k hk (by omega) hkmax

end RieselMinimumDag.RemainingCandidates47To509201RieselGate
