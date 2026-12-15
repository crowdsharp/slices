import W9LecamRatio7Dag.Specs

open scoped Classical

namespace W9LecamRatio7Dag.ReductionGate


theorem reduction_gate_ok : W9LecamRatio7Dag.Specs.ReductionGateSpec := by
  intro hl hq hs n p q h
  exact hs n p q (fun i => hq (p i) (q i) (h i).1 (h i).2.1
    (hl (p i) (q i) (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2))

end W9LecamRatio7Dag.ReductionGate
