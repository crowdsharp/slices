import W9KantorovichKappa8Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace W9KantorovichKappa8Dag.WeightedLinearSecantAggregationAdapter

theorem weighted_secant_sum_ok : Specs.WeightedLinearSecantAggregationAdapterSpec := by
  intro n w x hw hsecant
  calc
    _ = ∑ i : Fin n, (w i * x i + (8 : ℝ) * (w i / x i)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i : Fin n, w i * (x i + (8 : ℝ) / x i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [div_eq_mul_inv]
      ring
    _ ≤ ∑ i : Fin n, (9 : ℝ) * w i := by
      refine Finset.sum_le_sum ?_
      intro i _
      simpa only [mul_comm (w i) (9 : ℝ)] using mul_le_mul_of_nonneg_left (hsecant i) (hw i)
    _ = _ := (Finset.mul_sum _ _ _).symm

#print axioms weighted_secant_sum_ok
end W9KantorovichKappa8Dag.WeightedLinearSecantAggregationAdapter
