import W9BhatiaDavis10x21Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9BhatiaDavis10x21Dag.ZeroMeanUnitMassLinearCollapseAdapter


theorem zero_mean_collapse_ok : W9BhatiaDavis10x21Dag.Specs.ZeroMeanUnitMassLinearCollapseAdapterSpec := by
  intro V M W hW hM h
  linarith only [h, hW, hM]

end W9BhatiaDavis10x21Dag.ZeroMeanUnitMassLinearCollapseAdapter
