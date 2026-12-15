import MengerDualityDag.Specs
namespace MengerDualityDag.SeparatorMonotonicityAdapter
open MengerDualityDag.Specs
theorem separator_monotonicity_ok : SeparatorMonotonicityAdapterSpec := by
  intro n arc s t k h
  rintro ⟨S, hs, ht, hcard, hpaths⟩
  exact h ⟨S, hs, ht, Nat.lt_succ_of_lt hcard, hpaths⟩
#print axioms separator_monotonicity_ok
end MengerDualityDag.SeparatorMonotonicityAdapter
