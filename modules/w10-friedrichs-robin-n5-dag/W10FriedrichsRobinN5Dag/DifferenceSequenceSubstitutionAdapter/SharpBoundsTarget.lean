import W10FriedrichsRobinN5Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN5Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN5Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN5Dag.DifferenceSequenceSubstitutionAdapter
