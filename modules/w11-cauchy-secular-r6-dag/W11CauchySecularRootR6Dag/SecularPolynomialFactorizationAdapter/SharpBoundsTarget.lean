import W11CauchySecularRootR6Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11CauchySecularRootR6Dag.SecularPolynomialFactorizationAdapter

theorem secular_factor_ok : W11CauchySecularRootR6Dag.Specs.SecularPolynomialFactorizationAdapterSpec := by
  intro r h
  nlinarith only [h]

#print axioms secular_factor_ok

end W11CauchySecularRootR6Dag.SecularPolynomialFactorizationAdapter
