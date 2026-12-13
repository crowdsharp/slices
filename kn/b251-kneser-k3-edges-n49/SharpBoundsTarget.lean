import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 49 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 49 3) : ℝ) * ((Nat.choose (49 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_49_0 : Nat.choose 49 0 = 1 := Nat.choose_zero_right 49

private theorem choose_49_1 : Nat.choose 49 1 = 49 :=
  chooseStep 49 0 1 49 choose_49_0 (by decide +kernel)

private theorem choose_49_2 : Nat.choose 49 2 = 1176 :=
  chooseStep 49 1 49 1176 choose_49_1 (by decide +kernel)

private theorem choose_49_3 : Nat.choose 49 3 = 18424 :=
  chooseStep 49 2 1176 18424 choose_49_2 (by decide +kernel)

private theorem choose_46_0 : Nat.choose 46 0 = 1 := Nat.choose_zero_right 46

private theorem choose_46_1 : Nat.choose 46 1 = 46 :=
  chooseStep 46 0 1 46 choose_46_0 (by decide +kernel)

private theorem choose_46_2 : Nat.choose 46 2 = 1035 :=
  chooseStep 46 1 46 1035 choose_46_1 (by decide +kernel)

private theorem choose_46_3 : Nat.choose 46 3 = 15180 :=
  chooseStep 46 2 1035 15180 choose_46_2 (by decide +kernel)

theorem target_bound : target_pred (139838160 : ℝ) := by
  change (139838160 : ℝ) ≤ ((Nat.choose 49 3 : ℝ) * (Nat.choose 46 3 : ℝ)) / 2
  rw [choose_49_3, choose_46_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
