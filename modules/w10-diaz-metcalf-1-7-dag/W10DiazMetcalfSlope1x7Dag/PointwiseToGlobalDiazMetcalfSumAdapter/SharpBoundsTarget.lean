import W10DiazMetcalfSlope1x7Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace W10DiazMetcalfSlope1x7Dag.PointwiseToGlobalDiazMetcalfSumAdapter

theorem global_dm_sum_ok : Specs.PointwiseToGlobalDiazMetcalfSumAdapterSpec := by
  intro n u v h
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

#print axioms global_dm_sum_ok
end W10DiazMetcalfSlope1x7Dag.PointwiseToGlobalDiazMetcalfSumAdapter
