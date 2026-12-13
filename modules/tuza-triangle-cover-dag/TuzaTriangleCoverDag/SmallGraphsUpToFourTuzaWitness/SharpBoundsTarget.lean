import TuzaTriangleCoverDag.Specs

open scoped Classical

namespace TuzaTriangleCoverDag.SmallGraphsUpToFourTuzaWitness


theorem small_graphs_four_tuza_ok : TuzaTriangleCoverDag.Specs.SmallGraphsUpToFourTuzaWitnessSpec := by
  classical
  intro n adj hn _ _
  by_cases ht : ∃ a b c : Fin n, a < b ∧ b < c ∧ adj a b = true ∧ adj b c = true ∧ adj a c = true
  · obtain ⟨a, b, c, hab, hbc, eab, ebc, eac⟩ := ht
    let C : Finset (Fin n × Fin n) := Finset.univ.filter fun e =>
      e.1 < e.2 ∧ e.1.val / 2 = e.2.val / 2 ∧ adj e.1 e.2 = true
    refine ⟨{(a,b,c)}, C, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton] at ht
      subst t
      exact ⟨hab, hbc, eab, ebc, eac⟩
    · intro t ht u hu hne
      apply (hne ((Finset.mem_singleton.mp ht).trans (Finset.mem_singleton.mp hu).symm)).elim
    · intro e he
      have hp := (Finset.mem_filter.mp he).2
      exact ⟨hp.1, hp.2.2⟩
    · intro x y z hxy hyz exy eyz exz
      have contain (u v : Fin n) (ho : u < v) (hc : u.val/2 = v.val/2) (he : adj u v = true) :
          (u,v) ∈ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hc, he⟩
      by_cases he : x.val / 2 = y.val / 2
      · exact Or.inl (contain x y hxy he exy)
      by_cases hf : y.val / 2 = z.val / 2
      · exact Or.inr (Or.inl (contain y z hyz hf eyz))
      · have hx := x.isLt
        have hy := y.isLt
        have hz := z.isLt
        exact Or.inr (Or.inr (contain x z (lt_trans hxy hyz) (by omega) exz))
    · let index (e : Fin n × Fin n) : Fin 2 :=
        ⟨e.1.val / 2, by have := e.1.isLt; omega⟩
      have hc : C.card ≤ (Finset.univ : Finset (Fin 2)).card := by
        apply Finset.card_le_card_of_injOn index (fun _ _ => Finset.mem_univ _)
        intro e he f hf hindex
        have h := congrArg Fin.val hindex
        change e.1.val/2 = f.1.val/2 at h
        have hc₁ := (Finset.mem_filter.mp he).2
        have hc₂ := (Finset.mem_filter.mp hf).2
        change e.1.val < e.2.val ∧ e.1.val / 2 = e.2.val / 2 ∧ adj e.1 e.2 = true at hc₁
        change f.1.val < f.2.val ∧ f.1.val / 2 = f.2.val / 2 ∧ adj f.1 f.2 = true at hc₂
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      simpa using hc
  · refine ⟨∅, ∅, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
    · simp
    · simp
    · simp
    · intro a b c hab hbc eab ebc eac
      exact (ht ⟨a, b, c, hab, hbc, eab, ebc, eac⟩).elim

end TuzaTriangleCoverDag.SmallGraphsUpToFourTuzaWitness
