import W10UnivariateSzDeg5Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg5Dag.ReductionGate


theorem reduction_gate_ok : W10UnivariateSzDeg5Dag.Specs.ReductionGateSpec := by
  intro roots trans cast P S hP hd
  exact cast _ (trans _ _ (roots P S hP) hd)

end W10UnivariateSzDeg5Dag.ReductionGate
