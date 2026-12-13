import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

namespace SharpBounds

/-- Jordan Totient J_7(n) at n = 50 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((50 : ℝ) ^ 7 * ∏ p ∈ (50 : ℕ).primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 7)))

end SharpBounds

namespace SharpBounds
theorem jordan_exact : ((50 : ℝ) ^ 7 * ∏ p ∈ (50 : ℕ).primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 7))) = (775136562500 : ℝ) := by
  have hp : (50 : ℕ).primeFactors = {2,5} := by simp [Nat.primeFactors] <;> decide
  rw [hp]
  norm_num

theorem target_bound : target_pred (775136562500) := by
  unfold target_pred
  exact jordan_exact.ge

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.jordan_exact
