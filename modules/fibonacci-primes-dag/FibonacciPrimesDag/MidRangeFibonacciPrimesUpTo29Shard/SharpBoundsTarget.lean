import FibonacciPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace FibonacciPrimesDag.MidRangeFibonacciPrimesUpTo29Shard

theorem fib_primes_17_23_29_ok : Specs.MidRangeFibonacciPrimesUpTo29ShardSpec := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.fastFib_eq]
    change Nat.Prime 1597
    norm_num
  · rw [← Nat.fastFib_eq]
    change Nat.Prime 28657
    norm_num
  · rw [← Nat.fastFib_eq]
    change Nat.Prime 514229
    norm_num

#print axioms fib_primes_17_23_29_ok
end FibonacciPrimesDag.MidRangeFibonacciPrimesUpTo29Shard
