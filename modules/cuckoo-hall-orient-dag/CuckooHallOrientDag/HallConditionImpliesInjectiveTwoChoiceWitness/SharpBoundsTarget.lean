import CuckooHallOrientDag.Specs
import Mathlib.Combinatorics.Hall.Finite

namespace CuckooHallOrientDag.HallConditionImpliesInjectiveTwoChoiceWitness

theorem hall_two_choice_inj_ok : Specs.HallConditionImpliesInjectiveTwoChoiceWitnessSpec := by
  classical
  intro n m h₁ h₂ hHall
  let candidate (e : Fin m) : Finset (Fin n) := {h₁ e, h₂ e}
  have hc (A : Finset (Fin m)) : A.card ≤ (A.biUnion candidate).card := by
    convert hHall A using 2
    ext v
    simp [candidate, Finset.mem_biUnion]
  obtain ⟨slot, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' candidate).mp hc
  exact ⟨slot, hinj, fun e => by simpa [candidate] using hmem e⟩

end CuckooHallOrientDag.HallConditionImpliesInjectiveTwoChoiceWitness

#print axioms CuckooHallOrientDag.HallConditionImpliesInjectiveTwoChoiceWitness.hall_two_choice_inj_ok
