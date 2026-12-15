import W12FrankWolfeGapL9Dag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace W12FrankWolfeGapL9Dag.BaseHorizonInitialBoundWitness

theorem fw_base_horizon_ok : W12FrankWolfeGapL9Dag.Specs.BaseHorizonInitialBoundWitnessSpec := by
  intro h hh
  norm_num <;> linarith only [hh]

#print axioms fw_base_horizon_ok

end W12FrankWolfeGapL9Dag.BaseHorizonInitialBoundWitness
