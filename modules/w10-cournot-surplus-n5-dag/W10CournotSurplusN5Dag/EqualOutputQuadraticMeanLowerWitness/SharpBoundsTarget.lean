import W10CournotSurplusN5Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace W10CournotSurplusN5Dag.EqualOutputQuadraticMeanLowerWitness


theorem qm_cost_lower_ok : W10CournotSurplusN5Dag.Specs.EqualOutputQuadraticMeanLowerWitnessSpec := by
  intro q
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5)) q (fun _ => (1 : ℝ))
  simpa [nsmul_eq_mul, mul_comm] using h

end W10CournotSurplusN5Dag.EqualOutputQuadraticMeanLowerWitness
