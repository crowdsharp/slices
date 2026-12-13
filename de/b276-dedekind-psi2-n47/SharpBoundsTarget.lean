import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Generalized Dedekind ψ_2(n) at n = 47 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((47 : ℝ) ^ 2 * ∏ p ∈ (47 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 2)))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2210 : ℝ) := by
  unfold target_pred
  have h : (47 : ℕ).primeFactors = {47} := by simp [Nat.primeFactors] <;> decide
  rw [h]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
