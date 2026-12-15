import RomanoffDensityDag.Specs
namespace RomanoffDensityDag.ReductionGate
open RomanoffDensityDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro _ lower upper
  obtain ⟨lo, hlo⟩ := lower
  obtain ⟨hi, hhi⟩ := upper
  exact ⟨max lo hi, fun N hN => ⟨hlo N ((le_max_left _ _).trans hN),
    hhi N ((le_max_right _ _).trans hN)⟩⟩
#print axioms reduction_gate_ok
end RomanoffDensityDag.ReductionGate
