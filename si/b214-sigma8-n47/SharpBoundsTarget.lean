import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Divisor Power Sum σ₈(n) at n = 47 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ d ∈ Nat.divisors 47, ((d : ℝ) ^ 8))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (23811286661762 : ℝ) := by
  unfold target_pred
  have h : Nat.divisors 47 = {1,47} := by decide
  rw [h]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
