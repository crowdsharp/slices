import W9RoughgardenMu110Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RoughgardenMu110Dag.PointwiseQuadraticEdgeYoungWitness


theorem quad_edge_young_ok : W9RoughgardenMu110Dag.Specs.PointwiseQuadraticEdgeYoungWitnessSpec := by
  intro a x y ha
  nlinarith only [mul_nonneg ha (sq_nonneg ((10 : ℝ) * y - 2 * x)), mul_nonneg ha (sq_nonneg y)]

end W9RoughgardenMu110Dag.PointwiseQuadraticEdgeYoungWitness
