import FactorialPrimesDag.Specs

open scoped Classical

namespace FactorialPrimesDag.Beyond12FactorialPrimesGate

open FactorialPrimesDag.Specs

theorem beyond12_fact_primes_gate_ok : FactorialPrimesDag.Specs.Beyond12FactorialPrimesGateSpec := by
  intro hsmall hlarge N
  by_cases h : N ≤ 12
  · exact ⟨12, h, hsmall.2⟩
  · exact hlarge N (by omega)

end FactorialPrimesDag.Beyond12FactorialPrimesGate
