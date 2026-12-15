import W12SkewedChi2U11Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W12SkewedChi2U11Dag.SkewedChi2FinsetSumAggregationAdapter


theorem skewed_chi2_sum_ok : W12SkewedChi2U11Dag.Specs.SkewedChi2FinsetSumAggregationAdapterSpec := by
  intro n p q h
  simpa only [Finset.mul_sum, ← Finset.sum_add_distrib] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

end W12SkewedChi2U11Dag.SkewedChi2FinsetSumAggregationAdapter
