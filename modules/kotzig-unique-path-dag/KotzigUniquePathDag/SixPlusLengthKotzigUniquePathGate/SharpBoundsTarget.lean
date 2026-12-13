import KotzigUniquePathDag.Specs

open scoped Classical

namespace KotzigUniquePathDag.SixPlusLengthKotzigUniquePathGate


theorem k6_plus_kotzig_pk_gate_ok : KotzigUniquePathDag.Specs.SixPlusLengthKotzigUniquePathGateSpec := by
  intro hshort hnear hsmall hlong k n adj hk hn hdiag hsym hpaths
  have h : KotzigUniquePathDag.Specs.IsUniquePkGraph k n adj := ⟨hdiag, hsym, hpaths⟩
  by_cases h5 : k ≤ 5
  · exact hsmall k n adj hk h5 hn h
  · by_cases hk' : n ≤ k
    · exact hshort k n adj hk hn hk' h
    · by_cases hnk : n ≤ k + 2
      · exact hnear k n adj hk (by omega) hnk h
      · exact hlong k n adj (by omega) (by omega) h

end KotzigUniquePathDag.SixPlusLengthKotzigUniquePathGate
