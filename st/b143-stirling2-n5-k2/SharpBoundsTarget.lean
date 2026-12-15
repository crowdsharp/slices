import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Stirling Second Kind S(5, 2) (n = 5, k = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ j ∈ Finset.range (2 + 1), ((-1 : ℤ) ^ (2 - j)) * (Nat.choose 2 j : ℤ) * (j : ℤ) ^ 5) / (Nat.factorial 2 : ℤ)) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (15 : ℝ) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose, Nat.factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
