import LandauRamanujanDag.Specs

namespace LandauRamanujanDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro _ asymptotic calibrate
  exact calibrate asymptotic

#print axioms reduction_gate_ok

end LandauRamanujanDag.ReductionGate
