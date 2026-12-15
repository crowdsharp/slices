import W12FrankWolfeGapL2Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12FrankWolfeGapL2Dag.BaseHorizonInitialBoundWitness


theorem fw_base_horizon_ok : W12FrankWolfeGapL2Dag.Specs.BaseHorizonInitialBoundWitnessSpec := by
  intro h₀ h
  norm_num
  linarith only [h]

end W12FrankWolfeGapL2Dag.BaseHorizonInitialBoundWitness
