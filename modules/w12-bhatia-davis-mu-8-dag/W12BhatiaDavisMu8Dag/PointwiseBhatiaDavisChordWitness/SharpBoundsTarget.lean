import W12BhatiaDavisMu8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12BhatiaDavisMu8Dag.PointwiseBhatiaDavisChordWitness


theorem bhatia_davis_chord_ok : W12BhatiaDavisMu8Dag.Specs.PointwiseBhatiaDavisChordWitnessSpec := by
  intro x hx hupper
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hupper)]

end W12BhatiaDavisMu8Dag.PointwiseBhatiaDavisChordWitness
