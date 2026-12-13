import W11RennieCauchy1x3Dag.Specs

open scoped Classical

namespace W11RennieCauchy1x3Dag.ReductionGate


theorem reduction_gate_ok : W11RennieCauchy1x3Dag.Specs.ReductionGateSpec := by
  intro hpoint hsum hnormalize n w x h hw
  exact hnormalize _ _ hw
    (hsum n w x (fun i => (h i).1) (fun i => hpoint (x i) (h i).2.1 (h i).2.2))

end W11RennieCauchy1x3Dag.ReductionGate
