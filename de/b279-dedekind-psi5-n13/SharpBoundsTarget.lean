import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Generalized Dedekind ψ_5(n) at n = 13 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((13 : ℝ) ^ 5 * ∏ p ∈ (13 : ℕ).primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 5)))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (371294) := by
  unfold target_pred
  have hp : (13:ℕ).primeFactors = {13} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
