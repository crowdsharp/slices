import BellmanFordKarpDag.Specs

open scoped Classical

namespace BellmanFordKarpDag.ReductionGate


theorem reduction_gate_ok : BellmanFordKarpDag.Specs.ReductionGateSpec := by
  intro walks cycles
  exact ⟨walks, cycles⟩

end BellmanFordKarpDag.ReductionGate
