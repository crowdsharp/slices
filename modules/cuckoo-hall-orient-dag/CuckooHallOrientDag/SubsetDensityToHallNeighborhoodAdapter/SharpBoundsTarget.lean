import CuckooHallOrientDag.Specs

open scoped Classical

namespace CuckooHallOrientDag.SubsetDensityToHallNeighborhoodAdapter


theorem density_to_hall_ok : CuckooHallOrientDag.Specs.SubsetDensityToHallNeighborhoodAdapterSpec := by
  classical
  intro n m h1 h2 density A
  let S := Finset.univ.filter (fun v : Fin n => ∃ e ∈ A, v = h1 e ∨ v = h2 e)
  have hsub : A ⊆ Finset.univ.filter (fun e => h1 e ∈ S ∧ h2 e ∈ S) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩⟩
  exact (Finset.card_le_card hsub).trans (density S)

end CuckooHallOrientDag.SubsetDensityToHallNeighborhoodAdapter
