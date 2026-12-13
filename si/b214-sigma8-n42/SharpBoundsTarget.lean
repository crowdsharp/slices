import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Divisor Power Sum σ₈(n) at n = 42 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 42, ((d : ℝ) ^ 8))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (9721958096068 : ℝ) := by
  unfold target_pred
  have h : Nat.divisors 42 = {1,2,3,6,7,14,21,42} := by decide
  rw [h]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
