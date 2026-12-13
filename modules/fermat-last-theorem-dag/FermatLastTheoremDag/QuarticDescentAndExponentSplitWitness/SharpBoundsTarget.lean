import FermatLastTheoremDag.Specs
import Mathlib.NumberTheory.FLT.Four

open scoped Classical

namespace FermatLastTheoremDag.QuarticDescentAndExponentSplitWitness


theorem quartic_descent_split_ok : FermatLastTheoremDag.Specs.QuarticDescentAndExponentSplitWitnessSpec := by
  constructor
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases htwo : 2 ∣ n
      · obtain ⟨k, hk⟩ := htwo
        by_cases h4 : k = 2
        · left
          exact ⟨1, by omega⟩
        · have hk₃ : 3 ≤ k := by omega
          rcases ih k (by omega) hk₃ with h | ⟨p, hp, hp₃, hpk⟩
          · exact Or.inl (h.trans ⟨2, by omega⟩)
          · exact Or.inr ⟨p, hp, hp₃, hpk.trans ⟨2, by omega⟩⟩
      · right
        have hp := Nat.minFac_prime (by omega : n ≠ 1)
        have hd := Nat.minFac_dvd n
        have hne : n.minFac ≠ 2 := fun h => htwo (h ▸ hd)
        exact ⟨n.minFac, hp, by have := hp.two_le; omega, hd⟩
  · intro a b c ha hb _ he
    have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
    have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
    exact not_fermat_42 (c := (c : ℤ)) ha' hb' (by exact_mod_cast he)

end FermatLastTheoremDag.QuarticDescentAndExponentSplitWitness
