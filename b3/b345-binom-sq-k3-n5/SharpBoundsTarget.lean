import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Weighted Squared Binomial Σ k^3 C(5, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (5 + 1), ((k : ℝ) ^ 3) * (((Nat.choose 5 k) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5250) := by
  unfold target_pred
  have h : Finset.range 6 = {0,1,2,3,4,5} := by decide
  rw [h]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
