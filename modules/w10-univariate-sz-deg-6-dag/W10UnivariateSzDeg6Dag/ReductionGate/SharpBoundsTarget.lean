import W10UnivariateSzDeg6Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg6Dag.ReductionGate


theorem reduction_gate_ok : W10UnivariateSzDeg6Dag.Specs.ReductionGateSpec := by
  intro roots trans cast P S hP hd
  exact cast _ (trans _ _ (roots P S hP) hd)

#print axioms reduction_gate_ok

end W10UnivariateSzDeg6Dag.ReductionGate
