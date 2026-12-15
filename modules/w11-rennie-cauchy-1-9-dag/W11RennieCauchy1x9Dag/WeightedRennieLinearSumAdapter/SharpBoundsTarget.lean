import W11RennieCauchy1x9Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W11RennieCauchy1x9Dag.WeightedRennieLinearSumAdapter


theorem weighted_rennie_sum_ok : W11RennieCauchy1x9Dag.Specs.WeightedRennieLinearSumAdapterSpec := by
  intro n w x hw hpoint
  calc
    _ = ∑ i : Fin n, w i * (x i + (9 : ℝ) / x i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [div_eq_mul_inv]
      ring1
    _ ≤ ∑ i : Fin n, (10 : ℝ) * w i :=
      Finset.sum_le_sum fun i _ => by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hpoint i) (hw i)
    _ = _ := by rw [Finset.mul_sum]

end W11RennieCauchy1x9Dag.WeightedRennieLinearSumAdapter
