import BrocardRamanujanDag.Specs

namespace BrocardRamanujanDag.SmallPrimeExclusionWitness

theorem small_prime_exclusion_ok : Specs.SmallPrimeExclusionWitnessSpec := by
  intro n m p _ h hp hpn hpm
  have hFactorial : p ∣ n.factorial := Nat.dvd_factorial hp.pos hpn
  have hSquare : p ∣ m^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hpm m
  rw [← h] at hSquare
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hFactorial).mpr hSquare))

end BrocardRamanujanDag.SmallPrimeExclusionWitness
