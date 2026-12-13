import JohnsonLindenstraussDag.Specs

open scoped Classical

namespace JohnsonLindenstraussDag.ReductionGate


theorem reduction_gate_ok : JohnsonLindenstraussDag.Specs.ReductionGateSpec := by
  intro _ _ existence
  exact existence

end JohnsonLindenstraussDag.ReductionGate
