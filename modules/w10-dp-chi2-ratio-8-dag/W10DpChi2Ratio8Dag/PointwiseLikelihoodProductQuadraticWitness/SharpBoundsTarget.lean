import W10DpChi2Ratio8Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10DpChi2Ratio8Dag.PointwiseLikelihoodProductQuadraticWitness

theorem likelihood_prod_quad_ok : Specs.PointwiseLikelihoodProductQuadraticWitnessSpec := by
  intro p q hpq hqp
  nlinarith only [(mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqp) :
    0 ≤ ((8 : ℝ) * q - p) * ((8 : ℝ) * p - q))]

#print axioms likelihood_prod_quad_ok
end W10DpChi2Ratio8Dag.PointwiseLikelihoodProductQuadraticWitness
