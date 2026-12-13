import LpMinimaxDualityDag.Specs

open scoped Classical

namespace LpMinimaxDualityDag.ReductionGate


theorem reduction_gate_ok : LpMinimaxDualityDag.Specs.ReductionGateSpec := by
  intro single ville m n A hm hn
  by_cases h : m = 1 ∨ n = 1
  · exact single m n A hm hn h
  · exact ville m n A (by omega) (by omega)

end LpMinimaxDualityDag.ReductionGate
