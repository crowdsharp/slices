import GaussRealClassOneDag.Specs

namespace GaussRealClassOneDag.Beyond17RealQuadraticClassOneGate

theorem beyond17_gauss_real_gate_ok : Specs.Beyond17RealQuadraticClassOneGateSpec := by
  intro small tail N
  by_cases hN : N ≤ 17
  · exact ⟨17, hN, small.2⟩
  · exact tail N (by omega)

#print axioms beyond17_gauss_real_gate_ok
end GaussRealClassOneDag.Beyond17RealQuadraticClassOneGate
