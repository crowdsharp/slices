import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Touchard 3-Colored Bell Number T_4(3) (n = 4, x = 3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (4 + 1), ((∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j)) * (Nat.choose k j : ℤ) * (j : ℤ) ^ 4) / (Nat.factorial k : ℤ)) * (3 ^ k : ℤ)) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (309) := by
  norm_num [target_pred, Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
