import CramerPrimeGapsDag.Specs

namespace CramerPrimeGapsDag.FactorialCompositeGapLowerWitness

open Specs

theorem factorial_composite_gap_ok : FactorialCompositeGapLowerWitnessSpec := by
  intro k hk m hm hprime
  have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  let d := m - Nat.factorial k
  have h2 : 2 ≤ d := by dsimp [d]; omega
  have hdk : d ≤ k := by dsimp [d]; omega
  have hfk := Nat.factorial_pos k
  have heq : Nat.factorial k + d = m := by dsimp [d]; omega
  have hd : d ∣ m := heq ▸ Nat.dvd_add (Nat.dvd_factorial (by omega) hdk) (dvd_refl d)
  rcases hprime.eq_one_or_self_of_dvd d hd with h | h <;> omega

#print axioms factorial_composite_gap_ok

end CramerPrimeGapsDag.FactorialCompositeGapLowerWitness
