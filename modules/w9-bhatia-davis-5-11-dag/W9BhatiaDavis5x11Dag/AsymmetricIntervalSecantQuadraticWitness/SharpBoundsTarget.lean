import W9BhatiaDavis5x11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9BhatiaDavis5x11Dag.AsymmetricIntervalSecantQuadraticWitness


theorem asym_secant_quad_ok : W9BhatiaDavis5x11Dag.Specs.AsymmetricIntervalSecantQuadraticWitnessSpec := by
  intro t hl hu
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

end W9BhatiaDavis5x11Dag.AsymmetricIntervalSecantQuadraticWitness
