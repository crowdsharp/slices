import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Divisor Power Sum σ₈(n) at n = 29 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 29, ((d : ℝ) ^ 8))

end SharpBounds

namespace SharpBounds
private theorem exact_value : (∑ k ∈ Nat.divisors 29, ((k : ℝ)^8)) = (500246412962 : ℝ) := by
  have hdiv : Nat.divisors 29 = {1, 29} := by decide
  rw [hdiv]
  norm_num

theorem target_bound : target_pred (500246412962 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (500246412962 : ℝ) := by
  simpa only [target_pred, exact_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
