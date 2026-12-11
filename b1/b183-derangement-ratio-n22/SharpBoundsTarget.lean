import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Derangement Probability D_22/22! (n = 22). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range (22 + 1), ((-1 : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (6563440628747948887/17841281393295360000) := by
  norm_num [target_pred, Finset.sum_range_succ]
end SharpBounds

#print axioms SharpBounds.target_bound
