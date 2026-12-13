import BrouwerLaplacianSumDag.Specs

namespace BrouwerLaplacianSumDag.IntermediateRanksBrouwerLaplacianGate

open BrouwerLaplacianSumDag.Specs

theorem interm_brouwer_gate_ok : IntermediateRanksBrouwerLaplacianGateSpec := by
  intro first top second middle n k hk hkn G _ u hu
  by_cases h₁ : k = 1
  · subst k
    exact first n hkn G u hu
  by_cases h₂ : k = 2
  · subst k
    exact second n hkn G u hu
  by_cases ht : n - 1 ≤ k
  · exact top n k hk hkn ht G u hu
  exact middle n k (by omega) (by omega) G u hu

#print axioms interm_brouwer_gate_ok

end BrouwerLaplacianSumDag.IntermediateRanksBrouwerLaplacianGate
