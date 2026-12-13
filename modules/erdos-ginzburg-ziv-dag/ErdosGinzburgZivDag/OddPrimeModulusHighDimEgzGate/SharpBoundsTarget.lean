import ErdosGinzburgZivDag.Specs

open scoped Classical

namespace ErdosGinzburgZivDag.OddPrimeModulusHighDimEgzGate


theorem odd_prime_high_dim_egz_gate_ok : ErdosGinzburgZivDag.Specs.OddPrimeModulusHighDimEgzGateSpec := by
  intro htwo hone hmul hprime d n hd hn
  change Specs.HasZeroSumNSubset d n
  by_cases hdim : d = 1
  · subst d
    exact hone n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases htwo' : n = 2
    · subst n
      exact htwo d hd
    by_cases hp : n.Prime
    · exact hprime d n (by omega) hp (by omega)
    obtain ⟨a,⟨b,hab⟩,ha,halt⟩ := Nat.exists_dvd_of_not_prime2 hn hp
    have hb : 2 ≤ b := by
      by_contra! h
      have hh : b = 0 ∨ b = 1 := by omega
      rcases hh with rfl|rfl <;> simp_all
    have hblt : b < n := by
      have hh := Nat.mul_le_mul_right b ha
      omega
    rw [hab]
    exact hmul d a b hd ha hb (ih a halt ha) (ih b hblt hb)

end ErdosGinzburgZivDag.OddPrimeModulusHighDimEgzGate
