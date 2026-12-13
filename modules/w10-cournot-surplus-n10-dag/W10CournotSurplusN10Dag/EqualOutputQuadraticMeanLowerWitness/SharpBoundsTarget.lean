import W10CournotSurplusN10Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace W10CournotSurplusN10Dag.EqualOutputQuadraticMeanLowerWitness

theorem qm_cost_lower_ok : Specs.EqualOutputQuadraticMeanLowerWitnessSpec := by
  intro q
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 10 => (1 : ℝ)) q

#print axioms qm_cost_lower_ok
end W10CournotSurplusN10Dag.EqualOutputQuadraticMeanLowerWitness
