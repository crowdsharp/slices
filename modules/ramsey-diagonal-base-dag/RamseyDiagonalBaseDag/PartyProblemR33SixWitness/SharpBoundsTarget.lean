import RamseyDiagonalBaseDag.Specs

open scoped Classical

namespace RamseyDiagonalBaseDag.PartyProblemR33SixWitness

open RamseyDiagonalBaseDag.Specs

private theorem clique_triangle {N : ℕ} (red : Fin N → Fin N → Bool)
    (hsym : ∀ u v, red u v = red v u) {a b c : Fin N} {color : Bool}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : red a b = color) (eac : red a c = color) (ebc : red b c = color) :
    HasMonochromaticClique 3 N red := by
  have card : ({a, b, c} : Finset (Fin N)).card = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have same : ∀ u ∈ ({a, b, c} : Finset (Fin N)),
      ∀ v ∈ ({a, b, c} : Finset (Fin N)), u ≠ v → red u v = color := by
    intro u hu v hv hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | contradiction | assumption | rwa [hsym]
  cases color
  · exact Or.inr ⟨{a, b, c}, card, same⟩
  · exact Or.inl ⟨{a, b, c}, card, same⟩

private theorem clique_from_star {N : ℕ} (red : Fin N → Fin N → Bool)
    (hsym : ∀ u v, red u v = red v u) (a : Fin N) (color : Bool)
    (s : Finset (Fin N)) (hcard : 3 ≤ s.card)
    (hstar : ∀ u ∈ s, u ≠ a ∧ red a u = color) :
    HasMonochromaticClique 3 N red := by
  by_cases hedge : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ red u v = color
  · obtain ⟨u, hu, v, hv, huv, he⟩ := hedge
    exact clique_triangle red hsym (Ne.symm (hstar u hu).1)
      (Ne.symm (hstar v hv).1) huv (hstar u hu).2 (hstar v hv).2 he
  · obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hcard
    have same : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → red u v = !color := by
      intro u hu v hv huv
      have hne : red u v ≠ color := fun he => hedge ⟨u, hts hu, v, hts hv, huv, he⟩
      cases color <;> cases hc : red u v <;> (first | rfl | exact (hne hc).elim)
    cases color
    · exact Or.inl ⟨t, ht, same⟩
    · exact Or.inr ⟨t, ht, same⟩
theorem party_problem_r33_ok : RamseyDiagonalBaseDag.Specs.PartyProblemR33SixWitnessSpec := by
  constructor
  · intro N red hN _ hsym
    let a : Fin N := ⟨0, by omega⟩
    let b : Fin N := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have he := congrArg Fin.val h
      change 0 = 1 at he
      contradiction
    have card : ({a, b} : Finset (Fin N)).card = 2 := Finset.card_eq_two.mpr ⟨a, b, hab, rfl⟩
    have same : ∀ u ∈ ({a, b} : Finset (Fin N)),
        ∀ v ∈ ({a, b} : Finset (Fin N)), u ≠ v → red u v = red a b := by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      all_goals first | contradiction | rfl | exact hsym _ _
    cases hc : red a b
    · exact Or.inr ⟨{a, b}, card, fun u hu v hv huv => (same u hu v hv huv).trans hc⟩
    · exact Or.inl ⟨{a, b}, card, fun u hu v hv huv => (same u hu v hv huv).trans hc⟩
  · intro N red hN _ hsym
    let a : Fin N := ⟨0, by omega⟩
    let others : Finset (Fin N) := Finset.univ.erase a
    have hOthers : others.card = N - 1 := by simp [others]
    let yes := others.filter fun u => red a u = true
    let no := others.filter fun u => ¬ red a u = true
    have hcount : yes.card + no.card = others.card :=
      Finset.card_filter_add_card_filter_not (fun u => red a u = true)
    by_cases hyes : 3 ≤ yes.card
    · apply clique_from_star red hsym a true yes hyes
      intro u hu
      have h := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_erase.mp h.1).1, h.2⟩
    · have hno : 3 ≤ no.card := by omega
      apply clique_from_star red hsym a false no hno
      intro u hu
      have h := Finset.mem_filter.mp hu
      exact ⟨(Finset.mem_erase.mp h.1).1, Bool.eq_false_iff.mpr h.2⟩

end RamseyDiagonalBaseDag.PartyProblemR33SixWitness
