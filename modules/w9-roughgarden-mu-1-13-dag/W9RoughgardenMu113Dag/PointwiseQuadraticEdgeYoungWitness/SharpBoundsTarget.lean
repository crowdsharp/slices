import W9RoughgardenMu113Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RoughgardenMu113Dag.PointwiseQuadraticEdgeYoungWitness


theorem quad_edge_young_ok : W9RoughgardenMu113Dag.Specs.PointwiseQuadraticEdgeYoungWitnessSpec := by
  intro a x y ha
  nlinarith only [mul_nonneg ha (sq_nonneg ((13 : ℝ) * y - 2 * x)), mul_nonneg ha (sq_nonneg y)]

end W9RoughgardenMu113Dag.PointwiseQuadraticEdgeYoungWitness
