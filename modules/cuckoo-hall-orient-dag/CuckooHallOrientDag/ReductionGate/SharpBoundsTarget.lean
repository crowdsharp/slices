import CuckooHallOrientDag.Specs

open scoped Classical

namespace CuckooHallOrientDag.ReductionGate


theorem reduction_gate_ok : CuckooHallOrientDag.Specs.ReductionGateSpec := by
  intro forward transfer hall n m h1 h2
  exact ⟨forward n m h1 h2, fun hd => hall n m h1 h2 (transfer n m h1 h2 hd)⟩

end CuckooHallOrientDag.ReductionGate
