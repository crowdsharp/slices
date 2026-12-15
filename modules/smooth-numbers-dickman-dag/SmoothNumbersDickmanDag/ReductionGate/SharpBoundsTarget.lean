import SmoothNumbersDickmanDag.Specs

namespace SmoothNumbersDickmanDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro product_closure clamp short_interval
  exact clamp (short_interval product_closure)

#print axioms reduction_gate_ok

end SmoothNumbersDickmanDag.ReductionGate
