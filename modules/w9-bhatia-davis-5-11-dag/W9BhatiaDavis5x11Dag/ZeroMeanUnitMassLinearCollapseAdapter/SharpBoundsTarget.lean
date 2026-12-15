import W9BhatiaDavis5x11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9BhatiaDavis5x11Dag.ZeroMeanUnitMassLinearCollapseAdapter


theorem zero_mean_collapse_ok : W9BhatiaDavis5x11Dag.Specs.ZeroMeanUnitMassLinearCollapseAdapterSpec := by
  intro V M W hW hM h
  linarith only [h, hW, hM]

end W9BhatiaDavis5x11Dag.ZeroMeanUnitMassLinearCollapseAdapter
