import W12FrankWolfeGapL4Dag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace W12FrankWolfeGapL4Dag.BaseHorizonInitialBoundWitness

theorem fw_base_horizon_ok : W12FrankWolfeGapL4Dag.Specs.BaseHorizonInitialBoundWitnessSpec := by
  intro h hh
  norm_num <;> linarith only [hh]

#print axioms fw_base_horizon_ok

end W12FrankWolfeGapL4Dag.BaseHorizonInitialBoundWitness
