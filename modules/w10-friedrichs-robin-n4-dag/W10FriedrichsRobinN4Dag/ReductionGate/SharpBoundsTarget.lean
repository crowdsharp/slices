import W10FriedrichsRobinN4Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN4Dag.ReductionGate


theorem reduction_gate_ok : W10FriedrichsRobinN4Dag.Specs.ReductionGateSpec := by
  intro htel hcs hsub u
  exact hsub u (htel u) (hcs (u 0) (fun j => u (j + 1) - u j))

end W10FriedrichsRobinN4Dag.ReductionGate
