import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Simproc.Factors
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Generalized Dedekind ψ_4(n) at n = 33 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((33 : ℝ) ^ 4 * ∏ p ∈ (33 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 4)))

end SharpBounds

namespace SharpBounds
private theorem exact_value : ((33 : ℝ)^4 * ∏ p ∈ (33 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ)^4))) = (1200644 : ℝ) := by
  have hp : (33 : ℕ).primeFactors = {3, 11} := by
    simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num

theorem target_bound : target_pred (1200644 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (1200644 : ℝ) := by
  simpa only [target_pred, exact_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
