import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Simproc.Factors
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Generalized Dedekind ψ_4(n) at n = 26 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((26 : ℝ) ^ 4 * ∏ p ∈ (26 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 4)))

end SharpBounds

namespace SharpBounds
private theorem exact_value : ((26 : ℝ)^4 * ∏ p ∈ (26 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ)^4))) = (485554 : ℝ) := by
  have hp : (26 : ℕ).primeFactors = {2, 13} := by
    simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num

theorem target_bound : target_pred (485554 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (485554 : ℝ) := by
  simpa only [target_pred, exact_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
