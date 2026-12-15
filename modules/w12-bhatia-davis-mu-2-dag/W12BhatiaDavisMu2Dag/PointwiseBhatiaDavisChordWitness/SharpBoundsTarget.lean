import W12BhatiaDavisMu2Dag.Specs
import Mathlib.Tactic.Linarith

namespace W12BhatiaDavisMu2Dag.PointwiseBhatiaDavisChordWitness

theorem bhatia_davis_chord_ok : W12BhatiaDavisMu2Dag.Specs.PointwiseBhatiaDavisChordWitnessSpec := by
  intro x hx hhi
  have hproduct : 0 ≤ x * (5 - x) := mul_nonneg hx (sub_nonneg.mpr hhi)
  nlinarith only [hproduct]

#print axioms bhatia_davis_chord_ok

end W12BhatiaDavisMu2Dag.PointwiseBhatiaDavisChordWitness
