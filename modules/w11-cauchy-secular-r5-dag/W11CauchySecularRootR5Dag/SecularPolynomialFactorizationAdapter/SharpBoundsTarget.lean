import W11CauchySecularRootR5Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11CauchySecularRootR5Dag.SecularPolynomialFactorizationAdapter

theorem secular_factor_ok : W11CauchySecularRootR5Dag.Specs.SecularPolynomialFactorizationAdapterSpec := by
  intro r h
  nlinarith only [h]

#print axioms secular_factor_ok

end W11CauchySecularRootR5Dag.SecularPolynomialFactorizationAdapter
