import WagstaffNewMersenneDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WagstaffNewMersenneDag.CompositeSpecialPrime67Witness


theorem composite_special_prime_67_ok : WagstaffNewMersenneDag.Specs.CompositeSpecialPrime67WitnessSpec := by
  have hleft : ¬ Nat.Prime (2^67-1) :=
    Nat.not_prime_of_dvd_of_lt (m := 193707721) ⟨761838257287, by decide⟩ (by decide) (by decide)
  have hright : ¬ Nat.Prime ((2^67+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 7327657) ⟨6713103182899, by decide⟩ (by decide) (by decide)
  exact ⟨by norm_num, ⟨3, Or.inr (Or.inr (Or.inl (by decide)))⟩, hleft, hright,
    ⟨fun h => (hleft h).elim, fun h => (hright h).elim⟩⟩

end WagstaffNewMersenneDag.CompositeSpecialPrime67Witness
