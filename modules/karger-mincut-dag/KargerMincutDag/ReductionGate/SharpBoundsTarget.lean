import KargerMincutDag.Specs

open scoped Classical

namespace KargerMincutDag.ReductionGate


theorem reduction_gate_ok : KargerMincutDag.Specs.ReductionGateSpec := by
  intro hit survival
  exact ⟨hit,survival⟩

end KargerMincutDag.ReductionGate
