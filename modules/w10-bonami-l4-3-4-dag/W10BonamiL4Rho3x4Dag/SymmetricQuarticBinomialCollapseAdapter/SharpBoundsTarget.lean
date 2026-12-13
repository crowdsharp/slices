import W10BonamiL4Rho3x4Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W10BonamiL4Rho3x4Dag.SymmetricQuarticBinomialCollapseAdapter


theorem quartic_collapse_ok : W10BonamiL4Rho3x4Dag.Specs.SymmetricQuarticBinomialCollapseAdapterSpec := by
  intro a b
  ring

end W10BonamiL4Rho3x4Dag.SymmetricQuarticBinomialCollapseAdapter
