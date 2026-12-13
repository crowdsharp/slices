import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 47 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 47 3) : ℝ) * ((Nat.choose (47 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_47_0 : Nat.choose 47 0 = 1 := Nat.choose_zero_right 47

private theorem choose_47_1 : Nat.choose 47 1 = 47 :=
  chooseStep 47 0 1 47 choose_47_0 (by decide +kernel)

private theorem choose_47_2 : Nat.choose 47 2 = 1081 :=
  chooseStep 47 1 47 1081 choose_47_1 (by decide +kernel)

private theorem choose_47_3 : Nat.choose 47 3 = 16215 :=
  chooseStep 47 2 1081 16215 choose_47_2 (by decide +kernel)

private theorem choose_44_0 : Nat.choose 44 0 = 1 := Nat.choose_zero_right 44

private theorem choose_44_1 : Nat.choose 44 1 = 44 :=
  chooseStep 44 0 1 44 choose_44_0 (by decide +kernel)

private theorem choose_44_2 : Nat.choose 44 2 = 946 :=
  chooseStep 44 1 44 946 choose_44_1 (by decide +kernel)

private theorem choose_44_3 : Nat.choose 44 3 = 13244 :=
  chooseStep 44 2 946 13244 choose_44_2 (by decide +kernel)

theorem target_bound : target_pred (107375730 : ℝ) := by
  change (107375730 : ℝ) ≤ ((Nat.choose 47 3 : ℝ) * (Nat.choose 44 3 : ℝ)) / 2
  rw [choose_47_3, choose_44_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
