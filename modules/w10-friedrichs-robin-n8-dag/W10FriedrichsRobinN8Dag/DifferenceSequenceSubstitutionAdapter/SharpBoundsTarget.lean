import W10FriedrichsRobinN8Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN8Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN8Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN8Dag.DifferenceSequenceSubstitutionAdapter
