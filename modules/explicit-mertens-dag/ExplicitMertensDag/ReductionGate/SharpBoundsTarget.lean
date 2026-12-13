import ExplicitMertensDag.Specs
namespace ExplicitMertensDag.ReductionGate
open ExplicitMertensDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro small large perturb N hN
  change |mertensProd N - Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : ℝ)| ≤
    1 / (Real.log (N : ℝ)) ^ 2
  by_cases h : N ≤ 299
  · exact small N hN h
  · have h300 : 300 ≤ N := by omega
    exact perturb N (mertensProd N) h300 (large N h300).1 (large N h300).2
#print axioms reduction_gate_ok
end ExplicitMertensDag.ReductionGate
