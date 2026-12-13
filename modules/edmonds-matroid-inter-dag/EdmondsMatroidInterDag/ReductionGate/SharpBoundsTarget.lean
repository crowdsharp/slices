import EdmondsMatroidInterDag.Specs

open scoped Classical

namespace EdmondsMatroidInterDag.ReductionGate


theorem reduction_gate_ok : EdmondsMatroidInterDag.Specs.ReductionGateSpec := by
  intro _ _ minimax
  exact minimax

end EdmondsMatroidInterDag.ReductionGate
