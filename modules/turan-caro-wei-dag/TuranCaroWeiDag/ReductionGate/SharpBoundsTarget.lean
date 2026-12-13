import TuranCaroWeiDag.Specs

open scoped Classical

namespace TuranCaroWeiDag.ReductionGate


theorem reduction_gate_ok : TuranCaroWeiDag.Specs.ReductionGateSpec := by
  intro independent turan
  exact ⟨independent, turan⟩

end TuranCaroWeiDag.ReductionGate
