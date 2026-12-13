import W12RockafellarProxK1Dag.Specs

open scoped Classical

namespace W12RockafellarProxK1Dag.ReductionGate


theorem reduction_gate_ok : W12RockafellarProxK1Dag.Specs.ReductionGateSpec := by
  intro hsq hsum hdiv d u v gu gv hmono
  exact hdiv _ _ (hsum d u v gu gv (fun i => hsq (u i) (v i) (gu i) (gv i)) hmono)

end W12RockafellarProxK1Dag.ReductionGate
