import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Jordan Totient J_7(n) at n = 45 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((45 : ℝ) ^ 7 * ∏ p ∈ (45 : ℕ).primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 7)))

end SharpBounds

namespace SharpBounds
theorem jordan_exact : ((45 : ℝ) ^ 7 * ∏ p ∈ (45 : ℕ).primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 7))) = (373493812968 : ℝ) := by
  have hp : (45 : ℕ).primeFactors = {3,5} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num

theorem target_bound : target_pred (373493812968) := by
  unfold target_pred
  exact jordan_exact.ge

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.jordan_exact
