import GaleShapleyMatchingDag.Specs
import Mathlib.Data.Fintype.EquivFin

namespace GaleShapleyMatchingDag.FiniteMatchingInjectiveBijectiveAdapter

theorem fin_injective_bijective_ok : Specs.FiniteMatchingInjectiveBijectiveAdapterSpec :=
  fun _ _ hf => Finite.injective_iff_bijective.mp hf

#print axioms fin_injective_bijective_ok
end GaleShapleyMatchingDag.FiniteMatchingInjectiveBijectiveAdapter
