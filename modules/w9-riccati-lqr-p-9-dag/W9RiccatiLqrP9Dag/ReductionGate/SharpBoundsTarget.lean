import W9RiccatiLqrP9Dag.Specs

open scoped Classical

namespace W9RiccatiLqrP9Dag.ReductionGate


theorem reduction_gate_ok : W9RiccatiLqrP9Dag.Specs.ReductionGateSpec := by
  intro square telescope sumBound T x u dynamics
  have bound := sumBound T x u (fun t => by
    rw [dynamics t]
    exact square (x t) (u t))
  rw [telescope T x] at bound
  exact sub_le_iff_le_add.mp bound

end W9RiccatiLqrP9Dag.ReductionGate
