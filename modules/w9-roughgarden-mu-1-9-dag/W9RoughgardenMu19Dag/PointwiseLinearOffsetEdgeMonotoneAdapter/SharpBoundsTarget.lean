import W9RoughgardenMu19Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RoughgardenMu19Dag.PointwiseLinearOffsetEdgeMonotoneAdapter


theorem lin_offset_edge_ok : W9RoughgardenMu19Dag.Specs.PointwiseLinearOffsetEdgeMonotoneAdapterSpec := by
  intro b x y hb hx hy
  nlinarith only [mul_nonneg hx hb, mul_nonneg hy hb]

end W9RoughgardenMu19Dag.PointwiseLinearOffsetEdgeMonotoneAdapter
