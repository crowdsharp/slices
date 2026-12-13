import SeymourSecondNhdDag.Specs

open scoped Classical

namespace SeymourSecondNhdDag.MinOutDegreeZeroOrOneSeymourEliminator


theorem min_outdeg_le1_seymour_ok : SeymourSecondNhdDag.Specs.MinOutDegreeZeroOrOneSeymourEliminatorSpec := by
  classical
  intro n _ A _ asym ⟨v, hv⟩
  by_cases hzero : ∃ w, (Specs.firstOut A w).card = 0
  · obtain ⟨w, hw⟩ := hzero
    exact ⟨w, by rw [hw]; exact Nat.zero_le _⟩
  have hp (w : Fin n) : (Specs.firstOut A w).Nonempty := by
    have hne : (Specs.firstOut A w).card ≠ 0 := fun hw => hzero ⟨w, hw⟩
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have hv1 : (Specs.firstOut A v).card = 1 := by have := (hp v).card_pos; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hv1
  obtain ⟨w, hw⟩ := hp u
  have hvu : A v u = true := (Finset.mem_filter.mp (show u ∈ Specs.firstOut A v by simp [hu])).2
  have huw : A u w = true := (Finset.mem_filter.mp hw).2
  have hwv : w ≠ v := by
    intro he
    subst w
    rw [asym v u hvu] at huw
    contradiction
  have hnot : A v w = false := by
    apply Bool.eq_false_iff.mpr
    intro hvw
    have hz : w ∈ Specs.firstOut A v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
    have hwu : w = u := by simpa [hu] using hz
    subst w
    rw [asym u u huw] at huw
    contradiction
  have hsecond : w ∈ Specs.secondOut A v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hnot, u, hvu, huw⟩
  exact ⟨v, by rw [hv1]; exact Finset.card_pos.mpr ⟨w, hsecond⟩⟩

end SeymourSecondNhdDag.MinOutDegreeZeroOrOneSeymourEliminator
