import W10DpChi2Ratio10Dag.Specs

open scoped Classical

namespace W10DpChi2Ratio10Dag.ReductionGate


theorem reduction_gate_ok : W10DpChi2Ratio10Dag.Specs.ReductionGateSpec := by
  intro prodBound termBound aggregate n p q h hmass _
  exact aggregate n p q (fun i =>
    termBound (p i) (q i) (h i).2.1 (prodBound (p i) (q i) (h i).2.2.1 (h i).2.2.2)) hmass

end W10DpChi2Ratio10Dag.ReductionGate
