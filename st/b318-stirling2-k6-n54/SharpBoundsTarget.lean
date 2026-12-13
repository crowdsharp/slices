import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Stirling Number S(54, 6) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 : ℝ) / ((Nat.factorial 6) : ℝ) * ∑ j ∈ Finset.range (6 + 1), ((-1 : ℝ) ^ (6 - j)) * ((Nat.choose 6 j) : ℝ) * ((j : ℝ) ^ 54))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1454443713270449746545892977574122129433 : ℝ) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose, Nat.factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
