import W11CantelliTailT8Dag.Specs

open scoped Classical

namespace W11CantelliTailT8Dag.ReductionGate


theorem reduction_gate_ok : W11CantelliTailT8Dag.Specs.ReductionGateSpec := by
  intro htail hmoment hdivide n w x hw hmass hmean hvariance
  exact hdivide _ ((htail n w x hw).trans (hmoment n w x hmass hmean hvariance))

end W11CantelliTailT8Dag.ReductionGate
