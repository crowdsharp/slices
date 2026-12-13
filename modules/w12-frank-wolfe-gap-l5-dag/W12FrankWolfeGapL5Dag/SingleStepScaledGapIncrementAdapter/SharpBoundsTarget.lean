import W12FrankWolfeGapL5Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12FrankWolfeGapL5Dag.SingleStepScaledGapIncrementAdapter


theorem fw_step_inc_ok : W12FrankWolfeGapL5Dag.Specs.SingleStepScaledGapIncrementAdapterSpec := by
  intro j Aj Ajp1 hAj hstep
  push_cast
  linarith only [hAj, hstep]

end W12FrankWolfeGapL5Dag.SingleStepScaledGapIncrementAdapter
