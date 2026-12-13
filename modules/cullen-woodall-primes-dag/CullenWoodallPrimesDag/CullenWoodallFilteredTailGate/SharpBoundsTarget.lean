import CullenWoodallPrimesDag.Specs

open scoped Classical

namespace CullenWoodallPrimesDag.CullenWoodallFilteredTailGate


theorem cullen_woodall_tail_gate_ok : CullenWoodallPrimesDag.Specs.CullenWoodallFilteredTailGateSpec := by
  intro _ _ hprefix hCullen hWoodall
  constructor
  · intro N
    by_cases h : N ≤ 1
    · exact hprefix.1 N h
    · obtain ⟨n, hn, _, hp⟩ := hCullen N (by omega)
      exact ⟨n, hn, hp⟩
  · intro N
    by_cases h : N ≤ 6
    · exact hprefix.2 N h
    · exact hWoodall N (by omega)

end CullenWoodallPrimesDag.CullenWoodallFilteredTailGate
