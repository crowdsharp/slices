import FactorialPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace FactorialPrimesDag.SmallFactorialPrimeIndicesUpTo7Witness


theorem fact_primes_le7_ok : FactorialPrimesDag.Specs.SmallFactorialPrimeIndicesUpTo7WitnessSpec := by
  norm_num [FactorialPrimesDag.Specs.SmallFactorialPrimeIndicesUpTo7WitnessSpec,
    FactorialPrimesDag.Specs.isFactorialPrimeIndex, Nat.factorial]

end FactorialPrimesDag.SmallFactorialPrimeIndicesUpTo7Witness
