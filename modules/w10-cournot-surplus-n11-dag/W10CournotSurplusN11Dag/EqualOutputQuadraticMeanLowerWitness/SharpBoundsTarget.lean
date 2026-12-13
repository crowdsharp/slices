import W10CournotSurplusN11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace W10CournotSurplusN11Dag.EqualOutputQuadraticMeanLowerWitness

theorem qm_cost_lower_ok : Specs.EqualOutputQuadraticMeanLowerWitnessSpec := by
  intro q
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 11 => (1 : ℝ)) q

#print axioms qm_cost_lower_ok
end W10CournotSurplusN11Dag.EqualOutputQuadraticMeanLowerWitness
