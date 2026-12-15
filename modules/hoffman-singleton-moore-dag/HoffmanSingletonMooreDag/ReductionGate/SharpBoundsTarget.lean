import HoffmanSingletonMooreDag.Specs

open scoped Classical

namespace HoffmanSingletonMooreDag.ReductionGate


theorem reduction_gate_ok : HoffmanSingletonMooreDag.Specs.ReductionGateSpec := by
  intro moore eigenvalue
  exact ⟨moore, eigenvalue⟩

end HoffmanSingletonMooreDag.ReductionGate
