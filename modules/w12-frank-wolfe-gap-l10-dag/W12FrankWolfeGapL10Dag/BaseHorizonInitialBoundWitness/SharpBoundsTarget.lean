import W12FrankWolfeGapL10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12FrankWolfeGapL10Dag.BaseHorizonInitialBoundWitness


theorem fw_base_horizon_ok : W12FrankWolfeGapL10Dag.Specs.BaseHorizonInitialBoundWitnessSpec := by
  intro h₀ h
  norm_num
  linarith only [h]

end W12FrankWolfeGapL10Dag.BaseHorizonInitialBoundWitness
