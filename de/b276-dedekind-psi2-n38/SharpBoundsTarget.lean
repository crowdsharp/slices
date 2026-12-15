import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Generalized Dedekind ψ_2(n) at n = 38 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((38 : ℝ) ^ 2 * ∏ p ∈ (38 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 2)))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1810 : ℝ) := by
  unfold target_pred
  have h : (38 : ℕ).primeFactors = {2,19} := by simp [Nat.primeFactors] <;> decide
  rw [h]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
