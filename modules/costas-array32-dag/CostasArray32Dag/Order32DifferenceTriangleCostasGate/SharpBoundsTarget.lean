import CostasArray32Dag.Specs

open scoped Classical

namespace CostasArray32Dag.Order32DifferenceTriangleCostasGate


theorem order32_costas_gate_ok : CostasArray32Dag.Specs.Order32DifferenceTriangleCostasGateSpec := by
  intro _ criterion ⟨π, hπ, hd⟩
  exact ⟨π, hπ, criterion π hπ hd⟩

end CostasArray32Dag.Order32DifferenceTriangleCostasGate
