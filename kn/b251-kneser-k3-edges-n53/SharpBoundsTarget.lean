import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 53 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 53 3) : ℝ) * ((Nat.choose (53 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_53_0 : Nat.choose 53 0 = 1 := Nat.choose_zero_right 53

private theorem choose_53_1 : Nat.choose 53 1 = 53 :=
  chooseStep 53 0 1 53 choose_53_0 (by decide +kernel)

private theorem choose_53_2 : Nat.choose 53 2 = 1378 :=
  chooseStep 53 1 53 1378 choose_53_1 (by decide +kernel)

private theorem choose_53_3 : Nat.choose 53 3 = 23426 :=
  chooseStep 53 2 1378 23426 choose_53_2 (by decide +kernel)

private theorem choose_50_0 : Nat.choose 50 0 = 1 := Nat.choose_zero_right 50

private theorem choose_50_1 : Nat.choose 50 1 = 50 :=
  chooseStep 50 0 1 50 choose_50_0 (by decide +kernel)

private theorem choose_50_2 : Nat.choose 50 2 = 1225 :=
  chooseStep 50 1 50 1225 choose_50_1 (by decide +kernel)

private theorem choose_50_3 : Nat.choose 50 3 = 19600 :=
  chooseStep 50 2 1225 19600 choose_50_2 (by decide +kernel)

theorem target_bound : target_pred (229574800 : ℝ) := by
  change (229574800 : ℝ) ≤ ((Nat.choose 53 3 : ℝ) * (Nat.choose 50 3 : ℝ)) / 2
  rw [choose_53_3, choose_50_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
