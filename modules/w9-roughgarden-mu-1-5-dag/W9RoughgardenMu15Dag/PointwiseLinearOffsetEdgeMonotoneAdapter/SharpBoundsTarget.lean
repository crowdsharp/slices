import W9RoughgardenMu15Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RoughgardenMu15Dag.PointwiseLinearOffsetEdgeMonotoneAdapter


theorem lin_offset_edge_ok : W9RoughgardenMu15Dag.Specs.PointwiseLinearOffsetEdgeMonotoneAdapterSpec := by
  intro b x y hb hx hy
  nlinarith only [mul_nonneg hx hb, mul_nonneg hy hb]

end W9RoughgardenMu15Dag.PointwiseLinearOffsetEdgeMonotoneAdapter
