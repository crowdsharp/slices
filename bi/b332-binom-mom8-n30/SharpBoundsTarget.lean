import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Binomial 8th Moment M_8(30) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (30 + 1), ((k : ℝ) ^ 8) * ((Nat.choose 30 k) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_moment :
    (∑ k ∈ Finset.range (30 + 1), ((k : ℝ) ^ 8) * ((Nat.choose 30 k) : ℝ)) =
      (5988459173023580160 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (5988459173023580160 : ℝ) := by
  unfold target_pred
  rw [exact_moment]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (5988459173023580160 : ℝ) := by
  simpa only [target_pred, exact_moment] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
