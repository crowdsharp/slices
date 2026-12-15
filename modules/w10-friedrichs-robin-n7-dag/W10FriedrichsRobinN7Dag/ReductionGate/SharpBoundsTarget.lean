import W10FriedrichsRobinN7Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN7Dag.ReductionGate


theorem reduction_gate_ok : W10FriedrichsRobinN7Dag.Specs.ReductionGateSpec := by
  intro htel hcs hsub u
  exact hsub u (htel u) (hcs (u 0) (fun j => u (j + 1) - u j))

end W10FriedrichsRobinN7Dag.ReductionGate
