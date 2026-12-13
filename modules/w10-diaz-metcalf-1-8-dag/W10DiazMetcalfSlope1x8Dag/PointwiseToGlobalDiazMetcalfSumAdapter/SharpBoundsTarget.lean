import W10DiazMetcalfSlope1x8Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W10DiazMetcalfSlope1x8Dag.PointwiseToGlobalDiazMetcalfSumAdapter


theorem global_dm_sum_ok : W10DiazMetcalfSlope1x8Dag.Specs.PointwiseToGlobalDiazMetcalfSumAdapterSpec := by
  intro n u v h
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

end W10DiazMetcalfSlope1x8Dag.PointwiseToGlobalDiazMetcalfSumAdapter
