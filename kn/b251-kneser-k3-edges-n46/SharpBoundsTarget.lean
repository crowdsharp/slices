import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 46 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 46 3) : ℝ) * ((Nat.choose (46 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_46_0 : Nat.choose 46 0 = 1 := Nat.choose_zero_right 46

private theorem choose_46_1 : Nat.choose 46 1 = 46 :=
  chooseStep 46 0 1 46 choose_46_0 (by decide +kernel)

private theorem choose_46_2 : Nat.choose 46 2 = 1035 :=
  chooseStep 46 1 46 1035 choose_46_1 (by decide +kernel)

private theorem choose_46_3 : Nat.choose 46 3 = 15180 :=
  chooseStep 46 2 1035 15180 choose_46_2 (by decide +kernel)

private theorem choose_43_0 : Nat.choose 43 0 = 1 := Nat.choose_zero_right 43

private theorem choose_43_1 : Nat.choose 43 1 = 43 :=
  chooseStep 43 0 1 43 choose_43_0 (by decide +kernel)

private theorem choose_43_2 : Nat.choose 43 2 = 903 :=
  chooseStep 43 1 43 903 choose_43_1 (by decide +kernel)

private theorem choose_43_3 : Nat.choose 43 3 = 12341 :=
  chooseStep 43 2 903 12341 choose_43_2 (by decide +kernel)

theorem target_bound : target_pred (93668190 : ℝ) := by
  change (93668190 : ℝ) ≤ ((Nat.choose 46 3 : ℝ) * (Nat.choose 43 3 : ℝ)) / 2
  rw [choose_46_3, choose_43_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
