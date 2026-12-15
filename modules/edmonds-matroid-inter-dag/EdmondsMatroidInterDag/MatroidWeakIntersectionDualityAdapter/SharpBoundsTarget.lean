import EdmondsMatroidInterDag.Specs

open scoped Classical

namespace EdmondsMatroidInterDag.MatroidWeakIntersectionDualityAdapter


theorem matroid_weak_duality_ok : EdmondsMatroidInterDag.Specs.MatroidWeakIntersectionDualityAdapterSpec := by
  classical
  intro n r₁ r₂ I U _ _ h₁ h₂ _ _ hi₁ hi₂
  have bound (r : Finset (Fin n) → ℕ)
      (h : ∀ A e, r A ≤ r (insert e A) ∧ r (insert e A) ≤ r A + 1)
      (A B : Finset (Fin n)) (hab : A ⊆ B) :
      r A ≤ r B ∧ r B ≤ r A + (B \ A).card := by
    have add (D : Finset (Fin n)) : r A ≤ r (A ∪ D) ∧ r (A ∪ D) ≤ r A + D.card := by
      induction D using Finset.induction_on with
      | empty => simp
      | @insert i D hi ih =>
        rw [Finset.union_insert, Finset.card_insert_of_notMem hi]
        have hp := h (A ∪ D) i
        exact ⟨ih.1.trans hp.1, by omega⟩
    simpa [Finset.union_sdiff_of_subset hab] using add (B \ A)
  -- Restrict each independent rank to its side of the cut, as in record #2079.
  have restricted (r : Finset (Fin n) → ℕ)
      (h : ∀ A e, r A ≤ r (insert e A) ∧ r (insert e A) ≤ r A + 1)
      (hr : r I = I.card) (A : Finset (Fin n)) (ha : A ⊆ I) : A.card ≤ r A := by
    have hb := (bound r h A I ha).2
    rw [hr, Finset.card_sdiff_of_subset ha] at hb
    have hc := Finset.card_le_card ha
    omega
  have ha := restricted r₁ h₁ hi₁ (I ∩ U) Finset.inter_subset_left
  have hb := restricted r₂ h₂ hi₂ (I \ U) Finset.sdiff_subset
  have hu := (bound r₁ h₁ (I ∩ U) U Finset.inter_subset_right).1
  have hsub : I \ U ⊆ Finset.univ \ U := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
  have hv := (bound r₂ h₂ (I \ U) (Finset.univ \ U) hsub).1
  have hs := Finset.card_sdiff_add_card_inter I U
  omega

end EdmondsMatroidInterDag.MatroidWeakIntersectionDualityAdapter
