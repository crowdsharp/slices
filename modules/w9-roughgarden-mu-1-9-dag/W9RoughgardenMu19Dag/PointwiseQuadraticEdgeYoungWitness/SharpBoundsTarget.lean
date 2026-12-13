import W9RoughgardenMu19Dag.Specs
import Mathlib.Tactic.Linarith

namespace W9RoughgardenMu19Dag.PointwiseQuadraticEdgeYoungWitness

theorem quad_edge_young_ok : Specs.PointwiseQuadraticEdgeYoungWitnessSpec := by
  intro a x y ha
  nlinarith only [mul_nonneg ha (sq_nonneg (9 * y - 2 * x))]

#print axioms quad_edge_young_ok
end W9RoughgardenMu19Dag.PointwiseQuadraticEdgeYoungWitness
