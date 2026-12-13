import W9BhatiaDavis6x13Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W9BhatiaDavis6x13Dag.WeightedSecantMomentAggregationAdapter

theorem weighted_moment_agg_ok : Specs.WeightedSecantMomentAggregationAdapterSpec := by
  intro n w x hw hx
  calc
    _ ≤ ∑ i : Fin n, w i * ((7 : ℝ) * x i + 78) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

#print axioms weighted_moment_agg_ok
end W9BhatiaDavis6x13Dag.WeightedSecantMomentAggregationAdapter
