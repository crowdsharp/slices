import BrunsConstantDag.Specs
namespace BrunsConstantDag.ReductionGate
open BrunsConstantDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro tail lower sieve
  obtain ⟨M, C, hM, hC, hcount, hbudget⟩ := sieve
  exact tail.1 _ _ lower (tail.2 M C _ hM hC hcount hbudget)
#print axioms reduction_gate_ok
end BrunsConstantDag.ReductionGate
