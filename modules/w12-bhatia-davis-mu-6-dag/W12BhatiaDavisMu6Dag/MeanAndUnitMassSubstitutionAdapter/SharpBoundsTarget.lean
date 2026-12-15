import W12BhatiaDavisMu6Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12BhatiaDavisMu6Dag.MeanAndUnitMassSubstitutionAdapter


theorem mean_unit_mass_sub_ok : W12BhatiaDavisMu6Dag.Specs.MeanAndUnitMassSubstitutionAdapterSpec := by
  intro V S W hW hS hV
  rw [hW, hS] at hV
  linarith only [hV]

end W12BhatiaDavisMu6Dag.MeanAndUnitMassSubstitutionAdapter
