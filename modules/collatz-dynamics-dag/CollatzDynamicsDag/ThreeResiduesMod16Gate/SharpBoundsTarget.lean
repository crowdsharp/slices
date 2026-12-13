import CollatzDynamicsDag.Specs

open CollatzDynamicsDag.Specs

namespace CollatzDynamicsDag.ThreeResiduesMod16Gate

theorem three_residues_mod16_gate_ok : ThreeResiduesMod16GateSpec := by
  intro easy small₁ small₂ hard n hn
  change ReachesOne n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₁ : n ≤ 5000
    · exact small₁ n hn h₁
    by_cases h₂ : n ≤ 10000
    · exact small₂ n (by omega) h₂
    have hdesc : HasStrictDescent n := by
      by_cases h : n % 16 ∈ ({7, 11, 15} : Finset ℕ)
      · exact hard n (by omega) h
      · exact easy n (by omega) h
    obtain ⟨k, _, hpos, hlt⟩ := hdesc
    obtain ⟨j, hj⟩ := ih _ hlt hpos
    refine ⟨j + k, ?_⟩
    rw [Function.iterate_add_apply]
    exact hj

#print axioms three_residues_mod16_gate_ok

end CollatzDynamicsDag.ThreeResiduesMod16Gate
