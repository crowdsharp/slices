import ChevalleyWarningDag.Specs

open scoped Classical

namespace ChevalleyWarningDag.ReductionGate


theorem reduction_gate_ok : ChevalleyWarningDag.Specs.ReductionGateSpec := by
  intro _ _ indicator
  exact indicator

end ChevalleyWarningDag.ReductionGate
