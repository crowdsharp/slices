import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Binomial 6th-Power Sum Σ C(34, k)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (34 + 1), (((Nat.choose 34 k) : ℝ) ^ 6))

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

private def powerSum (n e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => powerSum n e k + chooseRow n k ^ e

private theorem powerSum_eq (n e k : ℕ) :
    powerSum n e k = ∑ j ∈ Finset.range k, n.choose j ^ e := by
  induction k with
  | zero => simp [powerSum]
  | succ k ih => rw [powerSum, Finset.sum_range_succ, chooseRow_eq, ih]

theorem row34_exact :
    (∑ k ∈ Finset.range (34 + 1), ((Nat.choose 34 k : ℕ) : ℝ)^6) = (488342703989145705140894071211162654508113971247964282180 : ℝ) := by
  have hNat := (powerSum_eq 34 6 (34 + 1)).symm.trans
    (show powerSum 34 6 (34 + 1) = 488342703989145705140894071211162654508113971247964282180 from rfl)
  exact_mod_cast hNat

theorem target_bound : target_pred (488342703989145705140894071211162654508113971247964282180 : ℝ) := by
  exact row34_exact.ge

end SharpBounds

#print axioms SharpBounds.target_bound
