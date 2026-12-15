import FibonacciPrimesDag.Specs

namespace FibonacciPrimesDag.PrimeIndexBeyond29FibonacciGate

theorem fib_primes_30plus_gate_ok : Specs.PrimeIndexBeyond29FibonacciGateSpec := by
  intro small tail N
  by_cases hN : N ≤ 29
  · exact ⟨29, hN, small.2.2⟩
  · obtain ⟨p, hp, _, hfib⟩ := tail N (by omega)
    exact ⟨p, hp, hfib⟩

#print axioms fib_primes_30plus_gate_ok
end FibonacciPrimesDag.PrimeIndexBeyond29FibonacciGate
