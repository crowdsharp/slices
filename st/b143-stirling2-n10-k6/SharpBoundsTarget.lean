import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Stirling Second Kind S(10, 6) (n = 10, k = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ j ∈ Finset.range (6 + 1), ((-1 : ℤ) ^ (6 - j)) * (Nat.choose 6 j : ℤ) * (j : ℤ) ^ 10) / (Nat.factorial 6 : ℤ)) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (22827 : ℝ) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose, Nat.factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
