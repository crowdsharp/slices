import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Stirling Second Kind S(11, 5) (n = 11, k = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ j ∈ Finset.range (5 + 1), ((-1 : ℤ) ^ (5 - j)) * (Nat.choose 5 j : ℤ) * (j : ℤ) ^ 11) / (Nat.factorial 5 : ℤ)) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (246730 : ℝ) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose, Nat.factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
