import W10BonamiL4Rho9x10Dag.Specs

namespace W10BonamiL4Rho9x10Dag.SquaredVariablesSubstitutionAdapter

theorem sq_vars_subst_ok : Specs.SquaredVariablesSubstitutionAdapterSpec :=
  fun _ _ h => sub_nonneg.mp h

#print axioms sq_vars_subst_ok
end W10BonamiL4Rho9x10Dag.SquaredVariablesSubstitutionAdapter
