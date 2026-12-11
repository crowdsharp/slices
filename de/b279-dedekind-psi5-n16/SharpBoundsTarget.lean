import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Generalized Dedekind ψ_5(n) at n = 16 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((16 : ℝ) ^ 5 * ∏ p ∈ (16 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 5)))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1081344) := by
  unfold target_pred
  have hp : (16:ℕ).primeFactors = {2} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
