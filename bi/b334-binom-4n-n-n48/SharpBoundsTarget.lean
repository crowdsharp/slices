import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·48, 48) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 48) 48) : ℝ))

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

theorem target_bound : target_pred (5152282489118958747064219711851810147683324100 : ℝ) := by
  change (5152282489118958747064219711851810147683324100 : ℝ) ≤ (Nat.choose 192 48 : ℝ)
  rw [← chooseRow_eq, show chooseRow 192 48 = 5152282489118958747064219711851810147683324100 from rfl]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
