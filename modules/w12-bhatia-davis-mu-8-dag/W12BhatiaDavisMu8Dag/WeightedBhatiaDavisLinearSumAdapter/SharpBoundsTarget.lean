import W12BhatiaDavisMu8Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace W12BhatiaDavisMu8Dag.WeightedBhatiaDavisLinearSumAdapter

theorem weighted_bd_sum_ok : W12BhatiaDavisMu8Dag.Specs.WeightedBhatiaDavisLinearSumAdapterSpec := by
  intro n w x hw hpoint
  calc
    (∑ i : Fin n, w i * (x i - (8 : ℝ)) ^ 2) ≤
        ∑ i : Fin n, w i * ((x i - (8 : ℝ)) + 72) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i)
    _ = (∑ i : Fin n, w i * x i) - (8 : ℝ) * (∑ i : Fin n, w i) +
        (72 : ℝ) * (∑ i : Fin n, w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

#print axioms weighted_bd_sum_ok

end W12BhatiaDavisMu8Dag.WeightedBhatiaDavisLinearSumAdapter
