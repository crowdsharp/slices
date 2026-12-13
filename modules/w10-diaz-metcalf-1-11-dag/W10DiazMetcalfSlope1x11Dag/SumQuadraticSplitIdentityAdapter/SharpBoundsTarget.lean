import W10DiazMetcalfSlope1x11Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace W10DiazMetcalfSlope1x11Dag.SumQuadraticSplitIdentityAdapter


theorem sum_quad_split_ok : W10DiazMetcalfSlope1x11Dag.Specs.SumQuadraticSplitIdentityAdapterSpec := by
  intro n u v
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

end W10DiazMetcalfSlope1x11Dag.SumQuadraticSplitIdentityAdapter
