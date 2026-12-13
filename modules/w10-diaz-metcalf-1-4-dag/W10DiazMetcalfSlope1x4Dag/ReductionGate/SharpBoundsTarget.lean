import W10DiazMetcalfSlope1x4Dag.Specs

open scoped Classical

namespace W10DiazMetcalfSlope1x4Dag.ReductionGate


theorem reduction_gate_ok : W10DiazMetcalfSlope1x4Dag.Specs.ReductionGateSpec := by
  intro hpoint hsplit hsum n u v h
  rw [← hsplit n u v]
  exact hsum n u v (fun i => hpoint (u i) (v i) (h i).2.1 (h i).2.2)

end W10DiazMetcalfSlope1x4Dag.ReductionGate
