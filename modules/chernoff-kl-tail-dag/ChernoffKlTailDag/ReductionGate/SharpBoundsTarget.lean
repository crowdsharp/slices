import ChernoffKlTailDag.Specs

open scoped Classical

namespace ChernoffKlTailDag.ReductionGate


theorem reduction_gate_ok : ChernoffKlTailDag.Specs.ReductionGateSpec := by
  intro legendre lower p a hp hpa ha
  obtain ⟨t, ht, hidentity⟩ := legendre p a hp hpa ha
  exact ⟨t, ht, hidentity, lower p a hp hpa ha⟩

end ChernoffKlTailDag.ReductionGate
