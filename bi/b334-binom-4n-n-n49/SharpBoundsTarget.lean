import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·49, 49) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 49) 49) : ℝ))

end SharpBounds

namespace SharpBounds

/-- Compute a binomial coefficient by the multiplicative recurrence along a row. -/
private def chooseRow (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseRow n k * (n - k) / (k + 1)

private theorem chooseRow_eq (n k : ℕ) : chooseRow n k = n.choose k := by
  induction k with
  | zero => exact (Nat.choose_zero_right n).symm
  | succ k ih =>
    rw [chooseRow, ih, ← Nat.choose_succ_right_eq,
      Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem target_bound : target_pred (48352074893210390026289043753964913424739808400 : ℝ) := by
  change (48352074893210390026289043753964913424739808400 : ℝ) ≤ (Nat.choose 196 49 : ℝ)
  rw [← chooseRow_eq, show chooseRow 196 49 = 48352074893210390026289043753964913424739808400 from rfl]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
