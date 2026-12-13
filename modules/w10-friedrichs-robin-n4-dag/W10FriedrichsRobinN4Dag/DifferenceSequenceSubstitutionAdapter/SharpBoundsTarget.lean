import W10FriedrichsRobinN4Dag.Specs

namespace W10FriedrichsRobinN4Dag.DifferenceSequenceSubstitutionAdapter

theorem diff_seq_subst_ok : Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u hu h
  rw [hu]
  exact h

#print axioms diff_seq_subst_ok
end W10FriedrichsRobinN4Dag.DifferenceSequenceSubstitutionAdapter
