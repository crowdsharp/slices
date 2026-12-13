import W10FriedrichsRobinN7Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN7Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN7Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN7Dag.DifferenceSequenceSubstitutionAdapter
