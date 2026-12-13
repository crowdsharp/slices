import W9RoughgardenMu15Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RoughgardenMu15Dag.PointwiseQuadraticEdgeYoungWitness


theorem quad_edge_young_ok : W9RoughgardenMu15Dag.Specs.PointwiseQuadraticEdgeYoungWitnessSpec := by
  intro a x y ha
  nlinarith only [mul_nonneg ha (sq_nonneg ((5 : ℝ) * y - 2 * x)), mul_nonneg ha (sq_nonneg y)]

end W9RoughgardenMu15Dag.PointwiseQuadraticEdgeYoungWitness
