import W10DiazMetcalfSlope1x5Dag.Specs
import Mathlib.Tactic.Linarith

namespace W10DiazMetcalfSlope1x5Dag.PointwiseConeFactorizationWitness

theorem cone_factor_ok : Specs.PointwiseConeFactorizationWitnessSpec := by
  intro u v huv hvu
  nlinarith only [(mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hvu) :
    0 ≤ (v - u) * ((5 : ℝ) * u - v))]

#print axioms cone_factor_ok
end W10DiazMetcalfSlope1x5Dag.PointwiseConeFactorizationWitness
