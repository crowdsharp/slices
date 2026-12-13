import W10BonamiL4Rho8x9Dag.Specs
import Mathlib.Tactic.Ring

namespace W10BonamiL4Rho8x9Dag.SymmetricQuarticBinomialCollapseAdapter

theorem quartic_collapse_ok : Specs.SymmetricQuarticBinomialCollapseAdapterSpec := by
  intro a b
  ring

#print axioms quartic_collapse_ok
end W10BonamiL4Rho8x9Dag.SymmetricQuarticBinomialCollapseAdapter
