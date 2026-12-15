import W11ProphetCapH9Dag.Specs

namespace W11ProphetCapH9Dag.ReductionGate

theorem reduction_gate_ok : W11ProphetCapH9Dag.Specs.ReductionGateSpec := by
  intro hthreshold hidentity hle
  refine ⟨(9 : ℝ) / (17 : ℝ), hthreshold.1, hthreshold.2, ?_⟩
  intro α _ _
  exact hle _ _ (hidentity α)

#print axioms reduction_gate_ok

end W11ProphetCapH9Dag.ReductionGate
