import Roth3apDensityDag.Specs

namespace Roth3apDensityDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro invariance increment iterate
  exact iterate invariance increment

#print axioms reduction_gate_ok

end Roth3apDensityDag.ReductionGate
