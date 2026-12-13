import W10UnivariateSzDeg7Dag.Specs

open scoped Classical

namespace W10UnivariateSzDeg7Dag.ReductionGate


theorem reduction_gate_ok : W10UnivariateSzDeg7Dag.Specs.ReductionGateSpec := by
  intro roots trans cast P S hP hd
  exact cast _ (trans _ _ (roots P S hP) hd)

end W10UnivariateSzDeg7Dag.ReductionGate
