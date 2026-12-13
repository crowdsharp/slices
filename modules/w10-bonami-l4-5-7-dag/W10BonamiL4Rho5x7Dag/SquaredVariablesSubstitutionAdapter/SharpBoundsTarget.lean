import W10BonamiL4Rho5x7Dag.Specs

open scoped Classical

namespace W10BonamiL4Rho5x7Dag.SquaredVariablesSubstitutionAdapter


theorem sq_vars_subst_ok : W10BonamiL4Rho5x7Dag.Specs.SquaredVariablesSubstitutionAdapterSpec := by
  intro a b h
  exact sub_nonneg.mp h

end W10BonamiL4Rho5x7Dag.SquaredVariablesSubstitutionAdapter
