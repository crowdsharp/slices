import W9PolyakCond2Dag.Specs

open scoped Classical

namespace W9PolyakCond2Dag.ReductionGate


theorem reduction_gate_ok : W9PolyakCond2Dag.Specs.ReductionGateSpec := by
  intro hExpand _ hCancel d u v h
  rw [hExpand d u v]
  exact hCancel _ _ _ h

end W9PolyakCond2Dag.ReductionGate
