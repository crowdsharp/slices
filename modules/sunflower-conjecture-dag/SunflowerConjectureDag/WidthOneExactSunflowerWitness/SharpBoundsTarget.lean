import SunflowerConjectureDag.Specs
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SunflowerConjectureDag.WidthOneExactSunflowerWitness


theorem width_one_sunflower_ok : SunflowerConjectureDag.Specs.WidthOneExactSunflowerWitnessSpec := by

  intro r hr F hWidth hf
  obtain ⟨S,hSF,hSr⟩ := Finset.exists_subset_card_eq (by omega : r ≤ F.card)
  refine ⟨S,hSF,hSr,∅,?_⟩
  intro A hA B hB hne
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxA,hxB⟩ := Finset.mem_inter.mp hx
  have hAeq : ({x} : Finset ℕ) = A :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxA)
      (by simp [hWidth A (hSF hA)])
  have hBeq : ({x} : Finset ℕ) = B :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxB)
      (by simp [hWidth B (hSF hB)])
  exact hne (hAeq.symm.trans hBeq)


end SunflowerConjectureDag.WidthOneExactSunflowerWitness
