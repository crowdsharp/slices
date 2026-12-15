import W9PolyakCond3Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W9PolyakCond3Dag.OptimalStepContractionFactorIdentityAdapter


theorem opt_step_factor_id_ok : W9PolyakCond3Dag.Specs.OptimalStepContractionFactorIdentityAdapterSpec := by
  constructor <;> norm_num

end W9PolyakCond3Dag.OptimalStepContractionFactorIdentityAdapter
