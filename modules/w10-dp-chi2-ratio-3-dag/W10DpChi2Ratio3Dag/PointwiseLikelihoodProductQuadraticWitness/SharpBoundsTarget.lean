import W10DpChi2Ratio3Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10DpChi2Ratio3Dag.PointwiseLikelihoodProductQuadraticWitness

theorem likelihood_prod_quad_ok : Specs.PointwiseLikelihoodProductQuadraticWitnessSpec := by
  intro p q hpq hqp
  nlinarith only [(mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqp) :
    0 ≤ ((3 : ℝ) * q - p) * ((3 : ℝ) * p - q))]

#print axioms likelihood_prod_quad_ok
end W10DpChi2Ratio3Dag.PointwiseLikelihoodProductQuadraticWitness
