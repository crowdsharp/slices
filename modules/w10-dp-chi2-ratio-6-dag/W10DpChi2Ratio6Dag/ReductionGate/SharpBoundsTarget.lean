import W10DpChi2Ratio6Dag.Specs

namespace W10DpChi2Ratio6Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro product quotient aggregate n p q h hp _
  apply aggregate n p q _ hp
  intro i
  obtain ⟨_, hq, hpq, hqp⟩ := h i
  exact quotient _ _ hq (product _ _ hpq hqp)

#print axioms reduction_gate_ok
end W10DpChi2Ratio6Dag.ReductionGate
