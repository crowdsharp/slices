import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Derangement Probability D_21/21! (n = 21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range (21 + 1), ((-1 : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (72289643288657479/196503623737344000) := by
  norm_num [target_pred, Finset.sum_range_succ]
end SharpBounds

#print axioms SharpBounds.target_bound
