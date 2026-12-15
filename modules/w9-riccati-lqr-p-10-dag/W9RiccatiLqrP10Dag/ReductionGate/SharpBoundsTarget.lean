import W9RiccatiLqrP10Dag.Specs

namespace W9RiccatiLqrP10Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro stage telescope aggregate T x u trajectory
  have cost := aggregate T x u fun t => by
    rw [trajectory t]
    exact stage (x t) (u t)
  rw [telescope T x] at cost
  exact sub_le_iff_le_add.mp cost

#print axioms reduction_gate_ok
end W9RiccatiLqrP10Dag.ReductionGate
