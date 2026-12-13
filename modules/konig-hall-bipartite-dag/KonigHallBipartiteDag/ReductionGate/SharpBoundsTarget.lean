import KonigHallBipartiteDag.Specs

open scoped Classical

namespace KonigHallBipartiteDag.ReductionGate


theorem reduction_gate_ok : KonigHallBipartiteDag.Specs.ReductionGateSpec := by
  intro weakDuality hall
  exact ⟨weakDuality, hall⟩

end KonigHallBipartiteDag.ReductionGate
