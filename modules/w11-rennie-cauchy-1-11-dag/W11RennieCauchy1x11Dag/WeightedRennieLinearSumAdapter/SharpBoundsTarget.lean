import W11RennieCauchy1x11Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace W11RennieCauchy1x11Dag.WeightedRennieLinearSumAdapter

theorem weighted_rennie_sum_ok : W11RennieCauchy1x11Dag.Specs.WeightedRennieLinearSumAdapterSpec := by
  intro n w x hw hpoint
  calc
    (∑ i : Fin n, w i * x i) + (11 : ℝ) * (∑ i : Fin n, w i / x i)
        = ∑ i : Fin n, w i * (x i + (11 : ℝ) / x i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [div_eq_mul_inv]
          ring
    _ ≤ ∑ i : Fin n, w i * (12 : ℝ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i)
    _ = (12 : ℝ) * (∑ i : Fin n, w i) := by rw [← Finset.sum_mul, mul_comm]

#print axioms weighted_rennie_sum_ok

end W11RennieCauchy1x11Dag.WeightedRennieLinearSumAdapter
