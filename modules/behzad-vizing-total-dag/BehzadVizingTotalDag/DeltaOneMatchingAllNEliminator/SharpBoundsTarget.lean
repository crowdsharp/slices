import BehzadVizingTotalDag.Specs

namespace BehzadVizingTotalDag.DeltaOneMatchingAllNEliminator

open Specs

theorem delta_one_total_coloring_ok : DeltaOneMatchingAllNEliminatorSpec := by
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

#print axioms delta_one_total_coloring_ok

end BehzadVizingTotalDag.DeltaOneMatchingAllNEliminator
