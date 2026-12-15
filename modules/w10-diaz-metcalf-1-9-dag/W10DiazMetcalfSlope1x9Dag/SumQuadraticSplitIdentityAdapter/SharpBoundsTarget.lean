import W10DiazMetcalfSlope1x9Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace W10DiazMetcalfSlope1x9Dag.SumQuadraticSplitIdentityAdapter

theorem sum_quad_split_ok : Specs.SumQuadraticSplitIdentityAdapterSpec := by
  intro n u v
  rw [Finset.sum_add_distrib, Finset.mul_sum]

#print axioms sum_quad_split_ok
end W10DiazMetcalfSlope1x9Dag.SumQuadraticSplitIdentityAdapter
