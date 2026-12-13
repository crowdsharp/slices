import W9RoughgardenMu111Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9RoughgardenMu111Dag.PointwiseLinearOffsetEdgeMonotoneAdapter

theorem lin_offset_edge_ok : Specs.PointwiseLinearOffsetEdgeMonotoneAdapterSpec := by
  intro b x y hb hx hy
  linarith only [mul_nonneg hx hb, mul_nonneg hy hb]

#print axioms lin_offset_edge_ok
end W9RoughgardenMu111Dag.PointwiseLinearOffsetEdgeMonotoneAdapter
