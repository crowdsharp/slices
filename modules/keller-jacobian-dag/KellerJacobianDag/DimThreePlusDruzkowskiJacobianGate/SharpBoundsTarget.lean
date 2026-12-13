import KellerJacobianDag.Specs

namespace KellerJacobianDag.DimThreePlusDruzkowskiJacobianGate
open Specs

theorem dim3_druzkowski_gate_ok : DimThreePlusDruzkowskiJacobianGateSpec := by
  intro small _ two large n A F hj
  by_cases hsmall : n ≤ 1
  · exact small n A hsmall hj
  · by_cases htwo : n = 2
    · subst n
      exact two A hj
    · exact large n A (by omega) hj

#print axioms dim3_druzkowski_gate_ok
end KellerJacobianDag.DimThreePlusDruzkowskiJacobianGate
