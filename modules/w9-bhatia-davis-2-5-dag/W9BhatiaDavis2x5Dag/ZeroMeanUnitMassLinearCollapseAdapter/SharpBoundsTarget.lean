import W9BhatiaDavis2x5Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9BhatiaDavis2x5Dag.ZeroMeanUnitMassLinearCollapseAdapter


theorem zero_mean_collapse_ok : W9BhatiaDavis2x5Dag.Specs.ZeroMeanUnitMassLinearCollapseAdapterSpec := by
  intro V M W hW hM h
  linarith only [h, hW, hM]

end W9BhatiaDavis2x5Dag.ZeroMeanUnitMassLinearCollapseAdapter
