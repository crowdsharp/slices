import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·35, 35) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 35) 35) : ℝ))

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

theorem target_bound : target_pred (1204737078701967504794637416249040 : ℝ) := by
  change (1204737078701967504794637416249040 : ℝ) ≤ (Nat.choose 140 35 : ℝ)
  rw [← chooseRow_eq, show chooseRow 140 35 = 1204737078701967504794637416249040 from rfl]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
