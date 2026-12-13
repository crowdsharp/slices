import W10FriedrichsRobinN9Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN9Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN9Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN9Dag.DifferenceSequenceSubstitutionAdapter
