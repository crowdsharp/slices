import KonigHallBipartiteDag.Specs

open scoped Classical

namespace KonigHallBipartiteDag.KonigMatchingCoverWeakDualityWitness


theorem konig_weak_duality_ok : KonigHallBipartiteDag.Specs.KonigMatchingCoverWeakDualityWitnessSpec := by
  classical
  intro m n k E L R CL CR hL hR he hc
  let s := Finset.univ.filter (fun t : Fin k => L t ∈ CL)
  have hl : s.card ≤ CL.card := by
    rw [← Finset.card_image_of_injective s hL]
    exact Finset.card_le_card (fun u hu => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp ht).2)
  have hr : (Finset.univ \ s).card ≤ CR.card := by
    rw [← Finset.card_image_of_injective _ hR]
    exact Finset.card_le_card (fun v hv => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
      exact (hc (L t) (R t) (he t)).resolve_left (fun h =>
        (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

end KonigHallBipartiteDag.KonigMatchingCoverWeakDualityWitness
