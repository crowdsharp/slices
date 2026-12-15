import W9BhatiaDavis6x13Dag.Specs

open scoped Classical

namespace W9BhatiaDavis6x13Dag.ReductionGate


theorem reduction_gate_ok : W9BhatiaDavis6x13Dag.Specs.ReductionGateSpec := by
  intro hsec hagg hcollapse n w x h hmass hmean
  exact hcollapse _ _ _ hmass hmean
    (hagg n w x (fun i => (h i).1) (fun i => hsec (x i) (h i).2.1 (h i).2.2))

end W9BhatiaDavis6x13Dag.ReductionGate
