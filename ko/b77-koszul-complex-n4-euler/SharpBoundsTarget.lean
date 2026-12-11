import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Koszul complex `K(x₁..x₄)` alternating rank sum `|∑ (-1)^i C(4, i)| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 4
  |∑ i ∈ Finset.range (n + 1), ((-1 : ℝ) ^ i) * ((Nat.choose n i : ℕ) : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose]

end SharpBounds

#print axioms SharpBounds.target_bound
