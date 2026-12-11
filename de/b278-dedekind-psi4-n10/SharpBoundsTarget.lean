import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Generalized Dedekind ψ_4(n) at n = 10 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((10 : ℝ) ^ 4 * ∏ p ∈ (10 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 4)))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (10642) := by
  unfold target_pred
  have hp : (10:ℕ).primeFactors = {2,5} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
