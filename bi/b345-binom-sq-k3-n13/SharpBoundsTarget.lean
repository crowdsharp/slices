import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Weighted Squared Binomial Σ k^3 C(13, k)² -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (13 + 1), ((k : ℝ) ^ 3) * (((Nat.choose 13 k) : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3199016548) := by
  unfold target_pred
  have h : Finset.range 14 = {0,1,2,3,4,5,6,7,8,9,10,11,12,13} := by decide
  rw [h]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
