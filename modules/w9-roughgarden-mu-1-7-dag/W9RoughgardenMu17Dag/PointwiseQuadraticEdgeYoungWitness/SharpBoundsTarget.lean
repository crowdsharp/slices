import W9RoughgardenMu17Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W9RoughgardenMu17Dag.PointwiseQuadraticEdgeYoungWitness


theorem quad_edge_young_ok : W9RoughgardenMu17Dag.Specs.PointwiseQuadraticEdgeYoungWitnessSpec := by
  intro a x y ha
  nlinarith only [mul_nonneg ha (sq_nonneg ((7 : ℝ) * y - 2 * x)), mul_nonneg ha (sq_nonneg y)]

end W9RoughgardenMu17Dag.PointwiseQuadraticEdgeYoungWitness
