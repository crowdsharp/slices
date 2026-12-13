import MissingMoore57Dag.Specs

namespace MissingMoore57Dag.GirthFiveNoTrianglesOrFourCyclesAdapter

theorem girth_five_moore_ok : Specs.GirthFiveNoTrianglesOrFourCyclesAdapterSpec := by
  classical
  intro n d adj h
  obtain ⟨loopless, symm, _, adjacent, nonadjacent⟩ := h
  refine ⟨?_, ?_⟩
  · intro a b c ⟨hab,hbc,hac⟩
    have hne : a ≠ b := by
      intro e
      subst b
      simp [loopless a] at hab
    let s := Finset.univ.filter fun w => adj a w = true ∧ adj b w = true
    have h0 : s.card = 0 := adjacent a b hne hab
    have hc : c ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac,hbc⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨c,hc⟩)) h0
  · intro a b c e hac hbe ⟨hab, hbc, hce, hea⟩
    let s := Finset.univ.filter fun w => adj a w = true ∧ adj c w = true
    have hb : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab,(symm c b).trans hbc⟩
    have he : e ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ e, (symm a e).trans hea,hce⟩
    have hsize : s.card ≤ 1 := by
      cases hacc : adj a c
      · exact (nonadjacent a c hac hacc).le
      · exact (adjacent a c hac hacc).le.trans zero_le_one
    exact hbe (Finset.card_le_one.mp hsize b hb e he)

#print axioms girth_five_moore_ok
end MissingMoore57Dag.GirthFiveNoTrianglesOrFourCyclesAdapter
