import W10DpChi2Ratio2Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10DpChi2Ratio2Dag.PointwiseLikelihoodProductQuadraticWitness


theorem likelihood_prod_quad_ok : W10DpChi2Ratio2Dag.Specs.PointwiseLikelihoodProductQuadraticWitnessSpec := by
  intro p q hp hq
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

end W10DpChi2Ratio2Dag.PointwiseLikelihoodProductQuadraticWitness
