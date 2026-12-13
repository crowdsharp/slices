import SchinzelHypothesisDag.Specs

open scoped Classical

namespace SchinzelHypothesisDag.MultiOrNonlinearSchinzelHypothesisGate


theorem multi_nonlinear_schinzel_gate_ok : SchinzelHypothesisDag.Specs.MultiOrNonlinearSchinzelHypothesisGateSpec := by
  intro hlinear _ _ hlarge k f hf hn N
  by_cases hk : k = 0
  · subst k
    exact hlinear.1 f N
  · by_cases he : 2 ≤ k ∨ ∃ i : Fin k, 2 ≤ (f i).natDegree
    · exact hlarge k f (by omega) he hf hn N
    · have hk' : k = 1 := by
        have hlt : ¬ 2 ≤ k := fun h => he (Or.inl h)
        omega
      subst k
      obtain ⟨hpos, hlc, hirr⟩ := hf 0
      have hdegree : (f 0).natDegree = 1 := by
        have hlt : ¬ 2 ≤ (f 0).natDegree := fun h => he (Or.inr ⟨0, h⟩)
        omega
      exact hlinear.2 f hdegree hlc hirr (fun p hp => by
        obtain ⟨n, nh⟩ := hn p hp
        exact ⟨n, nh 0⟩) N

end SchinzelHypothesisDag.MultiOrNonlinearSchinzelHypothesisGate
