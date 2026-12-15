import ChebyshevPrimeRaceDag.Specs

open scoped Classical

namespace ChebyshevPrimeRaceDag.ReductionGate

theorem reduction_gate_ok : ChebyshevPrimeRaceDag.Specs.ReductionGateSpec := by
  intro _ h3 h1
  exact ⟨h1, h3⟩

end ChebyshevPrimeRaceDag.ReductionGate
