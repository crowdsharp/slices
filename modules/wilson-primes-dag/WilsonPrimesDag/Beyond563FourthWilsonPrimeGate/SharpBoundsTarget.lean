import WilsonPrimesDag.Specs

open scoped Classical

namespace WilsonPrimesDag.Beyond563FourthWilsonPrimeGate


theorem beyond563_wilson_primes_gate_ok : WilsonPrimesDag.Specs.Beyond563FourthWilsonPrimeGateSpec := by
  intro h563 htail N
  by_cases hN : 563 ≤ N
  · exact htail N hN
  exact ⟨563, by omega, h563⟩

end WilsonPrimesDag.Beyond563FourthWilsonPrimeGate
