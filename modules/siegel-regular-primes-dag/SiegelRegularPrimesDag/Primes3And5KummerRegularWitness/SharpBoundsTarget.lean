import SiegelRegularPrimesDag.Specs

open scoped Classical

namespace SiegelRegularPrimesDag.Primes3And5KummerRegularWitness

open SiegelRegularPrimesDag.Specs

theorem p3_p5_kummer_regular_ok : SiegelRegularPrimesDag.Specs.Primes3And5KummerRegularWitnessSpec := by
  constructor
  · refine ⟨Nat.prime_three, by decide, ?_⟩
    intro k hk hle
    omega
  · refine ⟨Nat.prime_five, by decide, ?_⟩
    intro k hk hle
    have he : k = 1 := by omega
    subst k
    have hset : Finset.Ico 1 5 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hset]
    decide

end SiegelRegularPrimesDag.Primes3And5KummerRegularWitness
