import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Divisor Power Sum σ₈(n) at n = 22 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 22, ((d : ℝ) ^ 8))

end SharpBounds

namespace SharpBounds
private theorem exact_value : (∑ k ∈ Nat.divisors 22, ((k : ℝ)^8)) = (55090232674 : ℝ) := by
  have hdiv : Nat.divisors 22 = {1, 2, 11, 22} := by decide
  rw [hdiv]
  norm_num

theorem target_bound : target_pred (55090232674 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (55090232674 : ℝ) := by
  simpa only [target_pred, exact_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
