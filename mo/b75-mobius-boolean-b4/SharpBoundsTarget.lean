import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Möbius alternating sum over `B₄`: `|∑ k ∈ range 5, (-1)^k * C(4, k)| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 4
  |∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k) * ((Nat.choose n k : ℕ) : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ,Nat.choose]

end SharpBounds

#print axioms SharpBounds.target_bound
