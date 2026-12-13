import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 44 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 44 3) : ℝ) * ((Nat.choose (44 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_44_0 : Nat.choose 44 0 = 1 := Nat.choose_zero_right 44

private theorem choose_44_1 : Nat.choose 44 1 = 44 :=
  chooseStep 44 0 1 44 choose_44_0 (by decide +kernel)

private theorem choose_44_2 : Nat.choose 44 2 = 946 :=
  chooseStep 44 1 44 946 choose_44_1 (by decide +kernel)

private theorem choose_44_3 : Nat.choose 44 3 = 13244 :=
  chooseStep 44 2 946 13244 choose_44_2 (by decide +kernel)

private theorem choose_41_0 : Nat.choose 41 0 = 1 := Nat.choose_zero_right 41

private theorem choose_41_1 : Nat.choose 41 1 = 41 :=
  chooseStep 41 0 1 41 choose_41_0 (by decide +kernel)

private theorem choose_41_2 : Nat.choose 41 2 = 820 :=
  chooseStep 41 1 41 820 choose_41_1 (by decide +kernel)

private theorem choose_41_3 : Nat.choose 41 3 = 10660 :=
  chooseStep 41 2 820 10660 choose_41_2 (by decide +kernel)

theorem target_bound : target_pred (70590520 : ℝ) := by
  change (70590520 : ℝ) ≤ ((Nat.choose 44 3 : ℝ) * (Nat.choose 41 3 : ℝ)) / 2
  rw [choose_44_3, choose_41_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
