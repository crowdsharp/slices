import RecamanSurjectiveDag.Specs

open scoped Classical

namespace RecamanSurjectiveDag.UnboundednessOfRecamanSequenceWitness


theorem recaman_unbounded_ok : RecamanSurjectiveDag.Specs.UnboundednessOfRecamanSequenceWitnessSpec := by
  intro M
  open RecamanSurjectiveDag.Specs in
  by_cases h : M ≤ recaman M
  · exact ⟨M, h⟩
  · refine ⟨M + 1, ?_⟩
    have hstep : ¬ (M + 1 ≤ recaman M) := by omega
    rw [recaman, recamanList]
    have hne : ¬ (M + 1 ≤ (recamanList M).headD 0 ∧
        (recamanList M).headD 0 - (M + 1) ∉ recamanList M) :=
      fun hp => hstep hp.1
    rw [ite_eq_right hne]
    simp only [List.headD_cons]
    omega

end RecamanSurjectiveDag.UnboundednessOfRecamanSequenceWitness
