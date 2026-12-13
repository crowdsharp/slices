import W9BhatiaDavis10x21Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W9BhatiaDavis10x21Dag.WeightedSecantMomentAggregationAdapter


theorem weighted_moment_agg_ok : W9BhatiaDavis10x21Dag.Specs.WeightedSecantMomentAggregationAdapterSpec := by
  intro n w x hw hx
  calc
    _ ≤ ∑ i, w i * ((11 : ℝ) * x i + (210 : ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)
    _ = ∑ i, ((11 : ℝ) * (w i * x i) + (210 : ℝ) * w i) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

end W9BhatiaDavis10x21Dag.WeightedSecantMomentAggregationAdapter
