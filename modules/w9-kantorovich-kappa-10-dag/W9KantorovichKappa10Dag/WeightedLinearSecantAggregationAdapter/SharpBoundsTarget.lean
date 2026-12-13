import W9KantorovichKappa10Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace W9KantorovichKappa10Dag.WeightedLinearSecantAggregationAdapter


theorem weighted_secant_sum_ok : W9KantorovichKappa10Dag.Specs.WeightedLinearSecantAggregationAdapterSpec := by
  intro n w x hw hx
  have h (i : Fin n) :
      w i * x i + (10 : ℝ) * (w i / x i) ≤ (11 : ℝ) * w i := by
    calc
      _ = w i * (x i + (10 : ℝ) / x i) := by
        simp only [mul_add]
        ring
      _ ≤ w i * (11 : ℝ) := mul_le_mul_of_nonneg_left (hx i) (hw i)
      _ = _ := mul_comm _ _
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end W9KantorovichKappa10Dag.WeightedLinearSecantAggregationAdapter
