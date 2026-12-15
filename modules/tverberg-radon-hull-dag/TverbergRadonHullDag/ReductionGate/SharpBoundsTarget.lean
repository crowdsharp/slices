import TverbergRadonHullDag.Specs

open scoped Classical

namespace TverbergRadonHullDag.ReductionGate


theorem reduction_gate_ok : TverbergRadonHullDag.Specs.ReductionGateSpec := by
  intro _ _ general
  exact general

end TverbergRadonHullDag.ReductionGate
