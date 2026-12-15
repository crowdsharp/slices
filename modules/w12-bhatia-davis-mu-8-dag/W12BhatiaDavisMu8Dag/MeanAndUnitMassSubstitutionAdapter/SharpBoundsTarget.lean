import W12BhatiaDavisMu8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12BhatiaDavisMu8Dag.MeanAndUnitMassSubstitutionAdapter


theorem mean_unit_mass_sub_ok : W12BhatiaDavisMu8Dag.Specs.MeanAndUnitMassSubstitutionAdapterSpec := by
  intro V S W hW hS hV
  rw [hW, hS] at hV
  linarith only [hV]

end W12BhatiaDavisMu8Dag.MeanAndUnitMassSubstitutionAdapter
