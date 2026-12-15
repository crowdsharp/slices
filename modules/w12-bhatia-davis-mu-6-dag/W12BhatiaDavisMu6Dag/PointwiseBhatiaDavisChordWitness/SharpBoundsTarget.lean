import W12BhatiaDavisMu6Dag.Specs
import Mathlib.Tactic.Linarith

namespace W12BhatiaDavisMu6Dag.PointwiseBhatiaDavisChordWitness

theorem bhatia_davis_chord_ok : W12BhatiaDavisMu6Dag.Specs.PointwiseBhatiaDavisChordWitnessSpec := by
  intro x hx hhi
  have hproduct : 0 ≤ x * (13 - x) := mul_nonneg hx (sub_nonneg.mpr hhi)
  nlinarith only [hproduct]

#print axioms bhatia_davis_chord_ok

end W12BhatiaDavisMu6Dag.PointwiseBhatiaDavisChordWitness
