import W12MinimaxRidgeNsr10Dag.Specs
import Mathlib.Tactic.Linarith

namespace W12MinimaxRidgeNsr10Dag.BoundedSignalAndNoiseMomentSumAdapter

theorem signal_noise_cap_ok : W12MinimaxRidgeNsr10Dag.Specs.BoundedSignalAndNoiseMomentSumAdapterSpec := by
  intro signal noise hsignal hnoise
  linarith only [hsignal, hnoise]

#print axioms signal_noise_cap_ok

end W12MinimaxRidgeNsr10Dag.BoundedSignalAndNoiseMomentSumAdapter
