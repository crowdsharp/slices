import W9LecamRatio10Dag.Specs

namespace W9LecamRatio10Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro envelope quotient aggregate n p q h
  refine aggregate n p q ?_
  intro i
  obtain ⟨hp, hq, hpq, hqp⟩ := h i
  exact quotient _ _ hp hq (envelope _ _ hp hq hpq hqp)

#print axioms reduction_gate_ok
end W9LecamRatio10Dag.ReductionGate
