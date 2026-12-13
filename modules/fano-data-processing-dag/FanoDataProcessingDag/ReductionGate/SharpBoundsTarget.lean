import FanoDataProcessingDag.Specs

open scoped Classical

namespace FanoDataProcessingDag.ReductionGate


theorem reduction_gate_ok : FanoDataProcessingDag.Specs.ReductionGateSpec := by
  intro kl entropy
  exact ⟨kl, entropy⟩

end FanoDataProcessingDag.ReductionGate
