import W10FriedrichsRobinN10Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN10Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN10Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN10Dag.DifferenceSequenceSubstitutionAdapter
