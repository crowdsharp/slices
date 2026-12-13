import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·50, 50) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 50) 50) : ℝ))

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

theorem target_bound : target_pred (453858377923246061067441390280868162761998660528 : ℝ) := by
  change (453858377923246061067441390280868162761998660528 : ℝ) ≤ (Nat.choose 200 50 : ℝ)
  rw [← chooseRow_eq, show chooseRow 200 50 = 453858377923246061067441390280868162761998660528 from rfl]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
