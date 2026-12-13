import W10BonamiL4Rho2x3Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W10BonamiL4Rho2x3Dag.SymmetricQuarticBinomialCollapseAdapter


theorem quartic_collapse_ok : W10BonamiL4Rho2x3Dag.Specs.SymmetricQuarticBinomialCollapseAdapterSpec := by
  intro a b
  ring

end W10BonamiL4Rho2x3Dag.SymmetricQuarticBinomialCollapseAdapter
