import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Stirling Second Kind S(9, 4) (n = 9, k = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ j ∈ Finset.range (4 + 1), ((-1 : ℤ) ^ (4 - j)) * (Nat.choose 4 j : ℤ) * (j : ℤ) ^ 9) / (Nat.factorial 4 : ℤ)) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (7770 : ℝ) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose, Nat.factorial]

end SharpBounds

#print axioms SharpBounds.target_bound
