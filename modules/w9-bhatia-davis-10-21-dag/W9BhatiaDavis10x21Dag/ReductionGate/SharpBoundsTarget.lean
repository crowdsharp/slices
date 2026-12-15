import W9BhatiaDavis10x21Dag.Specs

namespace W9BhatiaDavis10x21Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro secant aggregate collapse n w x h hmass hmean
  apply collapse _ _ _ hmass hmean
  exact aggregate n w x (fun i => (h i).1) fun i => secant (x i) (h i).2.1 (h i).2.2

#print axioms reduction_gate_ok
end W9BhatiaDavis10x21Dag.ReductionGate
