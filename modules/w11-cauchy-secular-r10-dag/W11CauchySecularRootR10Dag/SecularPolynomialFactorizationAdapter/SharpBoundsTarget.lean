import W11CauchySecularRootR10Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11CauchySecularRootR10Dag.SecularPolynomialFactorizationAdapter

open Specs

theorem secular_factor_ok : SecularPolynomialFactorizationAdapterSpec := by
  intro r h
  nlinarith only [h]

#print axioms secular_factor_ok

end W11CauchySecularRootR10Dag.SecularPolynomialFactorizationAdapter
