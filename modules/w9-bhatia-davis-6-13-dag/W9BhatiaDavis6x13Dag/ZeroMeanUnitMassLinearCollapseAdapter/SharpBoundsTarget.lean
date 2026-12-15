import W9BhatiaDavis6x13Dag.Specs

namespace W9BhatiaDavis6x13Dag.ZeroMeanUnitMassLinearCollapseAdapter

theorem zero_mean_collapse_ok : Specs.ZeroMeanUnitMassLinearCollapseAdapterSpec := by
  intro V M W hW hM h
  simpa [hW, hM] using h

#print axioms zero_mean_collapse_ok
end W9BhatiaDavis6x13Dag.ZeroMeanUnitMassLinearCollapseAdapter
