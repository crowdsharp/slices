import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Divisor Power Sum σ₈(n) at n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 34, ((d : ℝ) ^ 8))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1792769662594 : ℝ) := by
  unfold target_pred
  have h : Nat.divisors 34 = {1,2,17,34} := by decide
  rw [h]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
