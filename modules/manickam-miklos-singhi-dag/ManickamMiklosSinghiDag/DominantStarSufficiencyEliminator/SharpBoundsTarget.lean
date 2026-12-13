import ManickamMiklosSinghiDag.Specs

namespace ManickamMiklosSinghiDag.DominantStarSufficiencyEliminator

open ManickamMiklosSinghiDag.Specs

theorem dominant_star_mms_ok : DominantStarSufficiencyEliminatorSpec := by
  classical
  intro n k x i₀ hk _ hstar
  let source := (Finset.univ.erase i₀).powersetCard (k - 1)
  have size : source.card = Nat.choose (n - 1) (k - 1) := by
    simp [source, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  have no_center (S : Finset (Fin n)) (hS : S ∈ source) : i₀ ∉ S := by
    exact fun hi => Finset.notMem_erase i₀ _ ((Finset.mem_powersetCard.mp hS).1 hi)
  unfold HasMmsThreshold
  rw [← size]
  refine Finset.card_le_card_of_injOn (s := source) (fun S => insert i₀ S) ?_ ?_
  · intro S hS
    have hmem : insert i₀ S ∈ Finset.univ.powersetCard k := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem (no_center S hS), (Finset.mem_powersetCard.mp hS).2]
      omega
    exact Finset.mem_filter.mpr ⟨hmem, hstar _ hmem (Finset.mem_insert_self _ _)⟩
  · intro S hS T hT heq
    have he := congrArg (fun U : Finset (Fin n) => U.erase i₀) heq
    simpa [no_center S hS, no_center T hT] using he

#print axioms dominant_star_mms_ok

end ManickamMiklosSinghiDag.DominantStarSufficiencyEliminator
