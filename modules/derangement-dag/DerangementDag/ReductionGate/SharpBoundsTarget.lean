import DerangementDag.Specs
namespace DerangementDag.ReductionGate
open DerangementDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := fun first step series =>
  ⟨first, series first step⟩
#print axioms reduction_gate_ok
end DerangementDag.ReductionGate
