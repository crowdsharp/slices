import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Derangement Probability D_15/15! (n = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ k ∈ Finset.range (15 + 1), ((-1 : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (34361893981/93405312000) := by
  norm_num [target_pred, Finset.sum_range_succ]
end SharpBounds

#print axioms SharpBounds.target_bound
