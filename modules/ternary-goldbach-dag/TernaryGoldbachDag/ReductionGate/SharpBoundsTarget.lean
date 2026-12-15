import TernaryGoldbachDag.Specs
namespace TernaryGoldbachDag.ReductionGate
open TernaryGoldbachDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro _ large small N hN hodd
  obtain ⟨cutoff, _, hlarge⟩ := large
  by_cases h : cutoff ≤ N
  · exact hlarge N h hodd
  · exact small cutoff N hN (Nat.lt_of_not_ge h) hodd
#print axioms reduction_gate_ok
end TernaryGoldbachDag.ReductionGate
