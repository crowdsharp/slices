import ErdosHypergraphMatchingDag.Specs

open scoped Classical

namespace ErdosHypergraphMatchingDag.HigherUniformityErdosMatchingGate


theorem k3_s2_erdos_matching_gate_ok : ErdosHypergraphMatchingDag.Specs.HigherUniformityErdosMatchingGateSpec := by
  intro hsone heq hkTwo htail n k s hk hs hn F hF hM
  by_cases h1 : s = 1
  · subst s
    simpa [mul_comm] using hsone n k hk (by simpa [mul_comm] using hn) F hF hM
  by_cases h2 : k = 2
  · subst k
    exact hkTwo n s hs hn F hF hM
  by_cases he : n = k * (s + 1)
  · exact (heq n k s hk hs he F hF hM).trans (le_max_right _ _)
  · exact htail n k s (by omega) (by omega) (by omega) F hF hM

end ErdosHypergraphMatchingDag.HigherUniformityErdosMatchingGate
