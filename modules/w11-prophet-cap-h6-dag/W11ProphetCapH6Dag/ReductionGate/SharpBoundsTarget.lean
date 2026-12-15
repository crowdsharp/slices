import W11ProphetCapH6Dag.Specs

namespace W11ProphetCapH6Dag.ReductionGate

theorem reduction_gate_ok : W11ProphetCapH6Dag.Specs.ReductionGateSpec := by
  intro hthreshold hidentity hle
  refine ⟨(6 : ℝ) / (11 : ℝ), hthreshold.1, hthreshold.2, ?_⟩
  intro α _ _
  exact hle _ _ (hidentity α)

#print axioms reduction_gate_ok

end W11ProphetCapH6Dag.ReductionGate
