import W10FriedrichsRobinN11Dag.Specs

namespace W10FriedrichsRobinN11Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro telescope cauchy substitute u
  exact substitute u (telescope u) (cauchy (u 0) (fun j => u (j + 1) - u j))

#print axioms reduction_gate_ok
end W10FriedrichsRobinN11Dag.ReductionGate
