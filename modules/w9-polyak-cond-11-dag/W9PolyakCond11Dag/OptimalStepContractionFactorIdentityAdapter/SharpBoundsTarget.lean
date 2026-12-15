import W9PolyakCond11Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W9PolyakCond11Dag.OptimalStepContractionFactorIdentityAdapter


theorem opt_step_factor_id_ok : W9PolyakCond11Dag.Specs.OptimalStepContractionFactorIdentityAdapterSpec := by
  constructor <;> norm_num

end W9PolyakCond11Dag.OptimalStepContractionFactorIdentityAdapter
