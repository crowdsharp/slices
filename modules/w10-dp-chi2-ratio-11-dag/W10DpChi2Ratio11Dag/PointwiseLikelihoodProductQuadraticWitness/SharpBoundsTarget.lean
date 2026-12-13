import W10DpChi2Ratio11Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10DpChi2Ratio11Dag.PointwiseLikelihoodProductQuadraticWitness

theorem likelihood_prod_quad_ok : Specs.PointwiseLikelihoodProductQuadraticWitnessSpec := by
  intro p q hp hq
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

#print axioms likelihood_prod_quad_ok
end W10DpChi2Ratio11Dag.PointwiseLikelihoodProductQuadraticWitness
