import W10FriedrichsRobinN2Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN2Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN2Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN2Dag.DifferenceSequenceSubstitutionAdapter
