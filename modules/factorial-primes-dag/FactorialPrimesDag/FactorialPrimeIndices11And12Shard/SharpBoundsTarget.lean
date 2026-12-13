import FactorialPrimesDag.Specs
import Mathlib.Tactic.Primality

open scoped Classical

namespace FactorialPrimesDag.FactorialPrimeIndices11And12Shard


theorem fact_primes_11_12_ok : FactorialPrimesDag.Specs.FactorialPrimeIndices11And12ShardSpec := by
  constructor
  · refine ⟨by decide, Or.inl ?_⟩
    change Nat.Prime 39916801
    primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 7, 11] }])
  · refine ⟨by decide, Or.inr ?_⟩
    change Nat.Prime 479001599
    primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 53, 4518883] },
      .lucas { root := 2, primeFactors := [2, 3, 67, 1249] },
      .lucas { root := 7, primeFactors := [2, 3, 13] }])

end FactorialPrimesDag.FactorialPrimeIndices11And12Shard
