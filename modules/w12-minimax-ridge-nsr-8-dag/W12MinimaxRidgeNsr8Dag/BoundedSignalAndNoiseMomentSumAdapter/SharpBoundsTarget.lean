import W12MinimaxRidgeNsr8Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12MinimaxRidgeNsr8Dag.BoundedSignalAndNoiseMomentSumAdapter


theorem signal_noise_cap_ok : W12MinimaxRidgeNsr8Dag.Specs.BoundedSignalAndNoiseMomentSumAdapterSpec := by
  intro Sθ Sξ hθ hξ
  linarith only [hθ, hξ]

end W12MinimaxRidgeNsr8Dag.BoundedSignalAndNoiseMomentSumAdapter
