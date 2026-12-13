import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 50 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 50 3) : ℝ) * ((Nat.choose (50 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_50_0 : Nat.choose 50 0 = 1 := Nat.choose_zero_right 50

private theorem choose_50_1 : Nat.choose 50 1 = 50 :=
  chooseStep 50 0 1 50 choose_50_0 (by decide +kernel)

private theorem choose_50_2 : Nat.choose 50 2 = 1225 :=
  chooseStep 50 1 50 1225 choose_50_1 (by decide +kernel)

private theorem choose_50_3 : Nat.choose 50 3 = 19600 :=
  chooseStep 50 2 1225 19600 choose_50_2 (by decide +kernel)

private theorem choose_47_0 : Nat.choose 47 0 = 1 := Nat.choose_zero_right 47

private theorem choose_47_1 : Nat.choose 47 1 = 47 :=
  chooseStep 47 0 1 47 choose_47_0 (by decide +kernel)

private theorem choose_47_2 : Nat.choose 47 2 = 1081 :=
  chooseStep 47 1 47 1081 choose_47_1 (by decide +kernel)

private theorem choose_47_3 : Nat.choose 47 3 = 16215 :=
  chooseStep 47 2 1081 16215 choose_47_2 (by decide +kernel)

theorem target_bound : target_pred (158907000 : ℝ) := by
  change (158907000 : ℝ) ≤ ((Nat.choose 50 3 : ℝ) * (Nat.choose 47 3 : ℝ)) / 2
  rw [choose_50_3, choose_47_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
