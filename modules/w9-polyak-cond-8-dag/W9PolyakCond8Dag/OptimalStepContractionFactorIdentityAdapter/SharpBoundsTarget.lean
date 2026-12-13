import W9PolyakCond8Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W9PolyakCond8Dag.OptimalStepContractionFactorIdentityAdapter


theorem opt_step_factor_id_ok : W9PolyakCond8Dag.Specs.OptimalStepContractionFactorIdentityAdapterSpec := by
  constructor <;> norm_num

end W9PolyakCond8Dag.OptimalStepContractionFactorIdentityAdapter
