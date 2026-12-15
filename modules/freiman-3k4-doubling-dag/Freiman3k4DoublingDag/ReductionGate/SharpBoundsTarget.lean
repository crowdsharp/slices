import Freiman3k4DoublingDag.Specs

open scoped Classical

namespace Freiman3k4DoublingDag.ReductionGate


theorem reduction_gate_ok : Freiman3k4DoublingDag.Specs.ReductionGateSpec := by
  intro normalize span
  exact normalize span

end Freiman3k4DoublingDag.ReductionGate
