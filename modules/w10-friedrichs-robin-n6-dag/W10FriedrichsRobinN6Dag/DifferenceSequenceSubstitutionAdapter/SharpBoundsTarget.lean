import W10FriedrichsRobinN6Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN6Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN6Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN6Dag.DifferenceSequenceSubstitutionAdapter
