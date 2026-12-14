import ErdosGyarfasCyclesDag.Specs

open scoped Classical

namespace ErdosGyarfasCyclesDag.MinDegreeThreeForcesFourVerticesAdapter


theorem min_deg_three_four_vertices_ok : ErdosGyarfasCyclesDag.Specs.MinDegreeThreeForcesFourVerticesAdapterSpec := by

  intro n adj hn hloop hdeg
  let u : Fin n := ⟨0, by omega⟩
  have hSub : (Finset.univ.filter (fun v => adj u v = true)) ⊆ Finset.univ.erase u := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    have hv' := (Finset.mem_filter.mp hv).2
    rw [hloop] at hv'
    cases hv'
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hCard
  have hMin := hdeg u
  omega


end ErdosGyarfasCyclesDag.MinDegreeThreeForcesFourVerticesAdapter
