import CuckooHallOrientDag.Specs

namespace CuckooHallOrientDag.InjectiveSlotImpliesSubsetDensityWitness

theorem inj_slot_density_ok : Specs.InjectiveSlotImpliesSubsetDensityWitnessSpec := by
  rintro n m h₁ h₂ ⟨slot, hinj, hslot⟩ S
  apply Finset.card_le_card_of_injOn slot _ hinj.injOn
  intro e he
  have hh := (Finset.mem_filter.mp (show e ∈ _ from he)).2
  rcases hslot e with hh₁ | hh₂
  · exact hh₁ ▸ hh.1
  · exact hh₂ ▸ hh.2

end CuckooHallOrientDag.InjectiveSlotImpliesSubsetDensityWitness

#print axioms CuckooHallOrientDag.InjectiveSlotImpliesSubsetDensityWitness.inj_slot_density_ok
