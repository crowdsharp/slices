import FibonacciPrimesDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace FibonacciPrimesDag.SmallFibonacciPrimesUpTo13Witness


theorem fib_primes_le13_ok : FibonacciPrimesDag.Specs.SmallFibonacciPrimesUpTo13WitnessSpec := by
  change Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧
    Nat.Prime 13 ∧ Nat.Prime 89 ∧ Nat.Prime 233
  norm_num

end FibonacciPrimesDag.SmallFibonacciPrimesUpTo13Witness
