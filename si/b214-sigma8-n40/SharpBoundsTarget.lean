import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Divisor Power Sum σ₈(n) at n = 40 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 40, ((d : ℝ) ^ 8))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (6579317233634 : ℝ) := by
  unfold target_pred
  have h : Nat.divisors 40 = {1,2,4,5,8,10,20,40} := by decide
  rw [h]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
