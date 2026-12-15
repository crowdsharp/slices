import HouseholderQrDag.Specs
namespace HouseholderQrDag.ReductionGate
open HouseholderQrDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro preserve involution signed n hn x hx
  obtain ⟨v, hv, hzero⟩ := signed n hn x hx
  exact ⟨v, hv, fun y => preserve n v y hv, fun y => involution n v y hv, hzero⟩
#print axioms reduction_gate_ok
end HouseholderQrDag.ReductionGate
