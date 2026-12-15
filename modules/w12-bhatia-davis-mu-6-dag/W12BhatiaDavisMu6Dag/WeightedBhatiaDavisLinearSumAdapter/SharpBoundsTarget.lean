import W12BhatiaDavisMu6Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W12BhatiaDavisMu6Dag.WeightedBhatiaDavisLinearSumAdapter


theorem weighted_bd_sum_ok : W12BhatiaDavisMu6Dag.Specs.WeightedBhatiaDavisLinearSumAdapterSpec := by
  intro n w x hw hpoint
  calc
    _ ≤ ∑ i : Fin n, w i * ((x i - (6 : ℝ)) + (42 : ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i)
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring1

end W12BhatiaDavisMu6Dag.WeightedBhatiaDavisLinearSumAdapter
