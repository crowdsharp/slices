import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·42, 42) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 42) 42) : ℝ))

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

theorem target_bound : target_pred (7579171784770622106413562062455052726208 : ℝ) := by
  change (7579171784770622106413562062455052726208 : ℝ) ≤ (Nat.choose 168 42 : ℝ)
  rw [← chooseRow_eq, show chooseRow 168 42 = 7579171784770622106413562062455052726208 from rfl]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
