import W10DiazMetcalfSlope1x11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W10DiazMetcalfSlope1x11Dag.PointwiseConeFactorizationWitness


theorem cone_factor_ok : W10DiazMetcalfSlope1x11Dag.Specs.PointwiseConeFactorizationWitnessSpec := by
  intro u v hl hu
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

end W10DiazMetcalfSlope1x11Dag.PointwiseConeFactorizationWitness
