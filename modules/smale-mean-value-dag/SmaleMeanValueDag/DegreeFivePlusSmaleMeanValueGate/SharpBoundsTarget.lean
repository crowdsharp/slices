import SmaleMeanValueDag.Specs

namespace SmaleMeanValueDag.DegreeFivePlusSmaleMeanValueGate

theorem deg5_plus_smale_gate_ok : Specs.DegreeFivePlusSmaleMeanValueGateSpec := by
  intro small quartic _ large d P h₂ hdeg hm hzero hder
  by_cases h₃ : d ≤ 3
  · exact small d P h₂ h₃ hdeg hm hzero hder
  by_cases h₄ : d = 4
  · simpa [h₄] using quartic P (hdeg.trans h₄) hm hzero hder
  exact large d P (by omega) hdeg hm hzero hder

#print axioms deg5_plus_smale_gate_ok
end SmaleMeanValueDag.DegreeFivePlusSmaleMeanValueGate
