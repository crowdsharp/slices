import WilsonPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WilsonPrimesDag.WilsonPrimes5And13ExactWitness


theorem wilson_primes_5_13_ok : WilsonPrimesDag.Specs.WilsonPrimes5And13ExactWitnessSpec := by
  norm_num [Specs.WilsonPrimes5And13ExactWitnessSpec, Specs.isWilsonPrime, Nat.factorial]

end WilsonPrimesDag.WilsonPrimes5And13ExactWitness
