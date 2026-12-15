import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Weighted Squared Binomial Σ k^2 C(21, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (21 + 1), ((k : ℝ) ^ 2) * (((Nat.choose 21 k) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
private theorem exact_moment :
    (∑ k ∈ Finset.range (21 + 1), ((k : ℝ) ^ 2) * (((Nat.choose 21 k) : ℝ) ^ 2)) =
      (60790319209620 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (60790319209620 : ℝ) := by
  unfold target_pred
  rw [exact_moment]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (60790319209620 : ℝ) := by
  simpa only [target_pred, exact_moment] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
