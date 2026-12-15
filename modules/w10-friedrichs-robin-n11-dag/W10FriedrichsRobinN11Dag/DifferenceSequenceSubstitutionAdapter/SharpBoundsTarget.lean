import W10FriedrichsRobinN11Dag.Specs

open scoped Classical

namespace W10FriedrichsRobinN11Dag.DifferenceSequenceSubstitutionAdapter


theorem diff_seq_subst_ok : W10FriedrichsRobinN11Dag.Specs.DifferenceSequenceSubstitutionAdapterSpec := by
  intro u htel hbound
  rw [htel]
  exact hbound

end W10FriedrichsRobinN11Dag.DifferenceSequenceSubstitutionAdapter
