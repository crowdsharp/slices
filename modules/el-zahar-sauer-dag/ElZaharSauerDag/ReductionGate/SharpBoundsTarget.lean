import ElZaharSauerDag.Specs

open scoped Classical

namespace ElZaharSauerDag.ReductionGate

theorem reduction_gate_ok : ElZaharSauerDag.Specs.ReductionGateSpec := by
  intro small hom exp n m k hk G H hG hH
  by_cases h : k ≤ 2
  · exact small n m k h G H hG hH
  · have heq : k = 3 := by omega
    subst k
    exact exp hom n m G H hG hH

end ElZaharSauerDag.ReductionGate
