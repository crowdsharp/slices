import FarkasAlternativeDag.Specs

open scoped Classical

namespace FarkasAlternativeDag.ReductionGate


theorem reduction_gate_ok : FarkasAlternativeDag.Specs.ReductionGateSpec := by
  intro weak separation
  exact ⟨weak,separation⟩

end FarkasAlternativeDag.ReductionGate
