import W9BhatiaDavis4x9Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9BhatiaDavis4x9Dag.ZeroMeanUnitMassLinearCollapseAdapter


theorem zero_mean_collapse_ok : W9BhatiaDavis4x9Dag.Specs.ZeroMeanUnitMassLinearCollapseAdapterSpec := by
  intro V M W hW hM h
  linarith only [h, hW, hM]

end W9BhatiaDavis4x9Dag.ZeroMeanUnitMassLinearCollapseAdapter
