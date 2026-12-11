import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Touchard 2-Colored Bell Number T_10(2) (n = 10, x = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (10 + 1), ((∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j)) * (Nat.choose k j : ℤ) * (j : ℤ) ^ 10) / (Nat.factorial k : ℤ)) * (2 ^ k : ℤ)) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4412798) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
