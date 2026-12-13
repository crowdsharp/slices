import W12CasselsCauchy1x10Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12CasselsCauchy1x10Dag.WeightedCasselsLinearSumAdapter


theorem weighted_cassels_sum_ok : W12CasselsCauchy1x10Dag.Specs.WeightedCasselsLinearSumAdapterSpec := by
  intro n w x y hw hpoint
  have heach (i : Fin n) :
      w i * (x i) ^ 2 + (10 : ℝ) * (w i * (y i) ^ 2) ≤
        (11 : ℝ) * (w i * x i * y i) := by
    nlinarith only [mul_le_mul_of_nonneg_left (hpoint i) (hw i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => heach i)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

end W12CasselsCauchy1x10Dag.WeightedCasselsLinearSumAdapter
