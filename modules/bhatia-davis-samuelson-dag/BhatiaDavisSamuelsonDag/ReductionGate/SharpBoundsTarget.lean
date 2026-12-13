import BhatiaDavisSamuelsonDag.Specs

open scoped Classical

namespace BhatiaDavisSamuelsonDag.ReductionGate


theorem reduction_gate_ok : BhatiaDavisSamuelsonDag.Specs.ReductionGateSpec := by
  intro bd samuelson
  exact ⟨bd,samuelson⟩

end BhatiaDavisSamuelsonDag.ReductionGate
