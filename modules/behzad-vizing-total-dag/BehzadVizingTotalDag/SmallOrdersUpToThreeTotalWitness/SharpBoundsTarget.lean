import BehzadVizingTotalDag.Specs

namespace BehzadVizingTotalDag.SmallOrdersUpToThreeTotalWitness

open Specs

private theorem delta_zero_total_coloring_ok : DeltaZeroEdgelessEliminatorSpec := by
  intro n adj hdegree
  have hnone (u v : Fin n) (h : adj u v = true) : False := by
    have hv : v ∈ Finset.univ.filter (fun w => adj u w = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hpos := Finset.card_pos.mpr ⟨v, hv⟩
    exact (Nat.not_lt_of_ge (hdegree u)) hpos
  refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact fun u v h => (hnone u v h).elim
  · exact fun u v h => (hnone u v h).elim
  · exact fun u v _ h _ _ => (hnone u v h).elim

private theorem delta_one_total_coloring_ok : DeltaOneMatchingAllNEliminatorSpec := by
  classical
  intro n adj hirr hsym hdegree
  let vc (u : Fin n) : Fin 3 := if ∃ v, v < u ∧ adj u v = true then 0 else 1
  have hunique (u v w : Fin n) (hv : adj u v = true) (hw : adj u w = true) : v = w := by
    by_contra hne
    have htwo : 1 < (Finset.univ.filter (fun t => adj u t = true)).card :=
      Finset.one_lt_card_iff.mpr
        ⟨v, w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hne⟩
    exact (not_lt_of_ge (hdegree u)) htwo
  have hcolors (u v : Fin n) (huv : u < v) (he : adj u v = true) :
      vc u = 1 ∧ vc v = 0 := by
    have hnot : ¬ ∃ w, w < u ∧ adj u w = true := by
      rintro ⟨w, hw, hwedge⟩
      exact (not_lt_of_ge huv.le) ((hunique u w v hwedge he) ▸ hw)
    have hyes : ∃ w, w < v ∧ adj v w = true := ⟨u, huv, (hsym v u).trans he⟩
    simp [vc, hnot, hyes]
  refine ⟨vc, fun _ _ => 2, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro u v h
    have hne : u ≠ v := by
      rintro rfl
      simp [hirr] at h
    rcases lt_or_gt_of_ne hne with huv | hvu
    · obtain ⟨hu, hv⟩ := hcolors u v huv h
      rw [hu, hv]
      decide
    · obtain ⟨hv, hu⟩ := hcolors v u hvu ((hsym v u).trans h)
      rw [hu, hv]
      decide
  · intro u v _
    change vc u ≠ (2 : Fin 3)
    unfold vc
    split <;> decide
  · intro u v w hv hw hne
    exact (hne (hunique u v w hv hw)).elim

theorem small_orders_three_total_ok : SmallOrdersUpToThreeTotalWitnessSpec := by
  intro n Δ adj hn hirr hsym hdegree
  by_cases hd : 2 ≤ Δ
  · let vc (u : Fin n) : Fin (Δ + 2) := ⟨u.val, by omega⟩
    let ec (u v : Fin n) : Fin (Δ + 2) := ⟨3 - (u.val + v.val), by omega⟩
    have hdistinct (u v : Fin n) (h : adj u v = true) : u.val ≠ v.val := by
      intro he
      have heq := Fin.ext he
      subst v
      simp [hirr] at h
    refine ⟨vc, ec, ?_, ?_, ?_, ?_⟩
    · intro u v
      apply Fin.ext
      dsimp [ec]
      omega
    · intro u v h he
      have hval := congrArg Fin.val he
      exact hdistinct u v h hval
    · intro u v h he
      have hne := hdistinct u v h
      have huv := congrArg Fin.val he
      dsimp [vc, ec] at huv
      omega
    · intro u v w hv hw hne he
      have huv := hdistinct u v hv
      have huw := hdistinct u w hw
      have hvw : v.val ≠ w.val := fun hh => hne (Fin.ext hh)
      have hval := congrArg Fin.val he
      dsimp [ec] at hval
      omega
  · have h : Δ = 0 ∨ Δ = 1 := by omega
    rcases h with rfl | rfl
    · exact delta_zero_total_coloring_ok n adj hdegree
    · exact delta_one_total_coloring_ok n adj hirr hsym hdegree

#print axioms small_orders_three_total_ok

end BehzadVizingTotalDag.SmallOrdersUpToThreeTotalWitness
