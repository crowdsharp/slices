import ChvatalDownsetDag.Specs

open scoped Classical

namespace ChvatalDownsetDag.DimFourPlusRankThreeChvatalGate


theorem dim4_chvatal_downset_gate_ok : ChvatalDownsetDag.Specs.DimFourPlusRankThreeChvatalGateSpec := by
  classical
  intro trivial rank2 small large n D F hn hD hsub hF
  by_cases hne : F.Nonempty
  · by_cases hn₃ : n ≤ 3
    · exact small n D F hn hn₃ hD hsub hF
    · by_cases hhigh : ∃ A ∈ D, 3 ≤ A.card
      · exact large n D F (by omega) hne hhigh hD hsub hF
      · apply rank2 n D F hn hD _ hsub hF
        intro A hA
        have h : ¬ 3 ≤ A.card := fun hcard => hhigh ⟨A, hA, hcard⟩
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact trivial.1 n D hn

end ChvatalDownsetDag.DimFourPlusRankThreeChvatalGate
