import SeymourSecondNhdDag.Specs

open scoped Classical

namespace SeymourSecondNhdDag.MinOutDegreeTwoKanekoLockeEliminator

open SeymourSecondNhdDag.Specs

private theorem degreeTwo {n : ℕ} (A : Fin n → Fin n → Bool) (diag : ∀ u, A u u = false)
    (asym : ∀ u v, A u v = true → A v u = false)
    (lower : ∀ u, 2 ≤ (firstOut A u).card) (w : Fin n) (hw : (firstOut A w).card = 2) :
    (firstOut A w).card ≤ (secondOut A w).card := by
  obtain ⟨p, q, hpq, hp⟩ := Finset.card_eq_two.mp hw
  have choice : ∃ u v : Fin n, u ≠ v ∧ firstOut A w = {u, v} ∧ A u v = false := by
    cases h : A p q
    · exact ⟨p, q, hpq, hp, h⟩
    · exact ⟨q, p, Ne.symm hpq, by rwa [Finset.pair_comm], asym p q h⟩
  obtain ⟨u, v, _, hs, huv⟩ := choice
  have hwu : A w u = true := (Finset.mem_filter.mp (show u ∈ firstOut A w by simp [hs])).2
  have sub : firstOut A u ⊆ secondOut A w := by
    intro t ht
    have hut := (Finset.mem_filter.mp ht).2
    have htw : t ≠ w := by
      intro h
      subst t
      rw [asym w u hwu] at hut
      contradiction
    have hwt : A w t = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have membership : t ∈ firstOut A w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hs, Finset.mem_insert, Finset.mem_singleton] at membership
      rcases membership with rfl | rfl
      · rw [diag] at hut
        contradiction
      · rw [huv] at hut
        contradiction
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw, hwt, u, hwu, hut⟩
  exact hw ▸ (lower u).trans (Finset.card_le_card sub)
theorem min_outdeg2_kaneko_locke_ok : SeymourSecondNhdDag.Specs.MinOutDegreeTwoKanekoLockeEliminatorSpec := by
  intro n _ A diag asym lower ⟨w, hw⟩
  exact ⟨w, degreeTwo A diag asym lower w hw⟩

end SeymourSecondNhdDag.MinOutDegreeTwoKanekoLockeEliminator
