import W12CasselsCauchy1x11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12CasselsCauchy1x11Dag.PointwiseCasselsConeEnvelopeWitness


theorem cassels_cone_env_ok : W12CasselsCauchy1x11Dag.Specs.PointwiseCasselsConeEnvelopeWitnessSpec := by
  intro x y hlo hhi
  have hp := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith only [hp]

end W12CasselsCauchy1x11Dag.PointwiseCasselsConeEnvelopeWitness
