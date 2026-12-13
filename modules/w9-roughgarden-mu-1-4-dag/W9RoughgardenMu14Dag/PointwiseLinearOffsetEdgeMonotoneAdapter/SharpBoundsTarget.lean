import W9RoughgardenMu14Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RoughgardenMu14Dag.PointwiseLinearOffsetEdgeMonotoneAdapter


theorem lin_offset_edge_ok : W9RoughgardenMu14Dag.Specs.PointwiseLinearOffsetEdgeMonotoneAdapterSpec := by
  intro b x y hb hx hy
  nlinarith only [mul_nonneg hx hb, mul_nonneg hy hb]

end W9RoughgardenMu14Dag.PointwiseLinearOffsetEdgeMonotoneAdapter
