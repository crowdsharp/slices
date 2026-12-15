import W9BhatiaDavis4x9Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9BhatiaDavis4x9Dag.AsymmetricIntervalSecantQuadraticWitness

theorem asym_secant_quad_ok : Specs.AsymmetricIntervalSecantQuadraticWitnessSpec := by
  intro t hlo hhi
  have hlo' : 0 ≤ t + 4 := by linarith only [hlo]
  nlinarith only [mul_nonneg hlo' (sub_nonneg.mpr hhi)]

#print axioms asym_secant_quad_ok
end W9BhatiaDavis4x9Dag.AsymmetricIntervalSecantQuadraticWitness
