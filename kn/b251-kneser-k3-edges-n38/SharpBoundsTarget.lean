import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 38 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 38 3) : ℝ) * ((Nat.choose (38 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_38_0 : Nat.choose 38 0 = 1 := Nat.choose_zero_right 38

private theorem choose_38_1 : Nat.choose 38 1 = 38 :=
  chooseStep 38 0 1 38 choose_38_0 (by decide +kernel)

private theorem choose_38_2 : Nat.choose 38 2 = 703 :=
  chooseStep 38 1 38 703 choose_38_1 (by decide +kernel)

private theorem choose_38_3 : Nat.choose 38 3 = 8436 :=
  chooseStep 38 2 703 8436 choose_38_2 (by decide +kernel)

private theorem choose_35_0 : Nat.choose 35 0 = 1 := Nat.choose_zero_right 35

private theorem choose_35_1 : Nat.choose 35 1 = 35 :=
  chooseStep 35 0 1 35 choose_35_0 (by decide +kernel)

private theorem choose_35_2 : Nat.choose 35 2 = 595 :=
  chooseStep 35 1 35 595 choose_35_1 (by decide +kernel)

private theorem choose_35_3 : Nat.choose 35 3 = 6545 :=
  chooseStep 35 2 595 6545 choose_35_2 (by decide +kernel)

theorem target_bound : target_pred (27606810 : ℝ) := by
  change (27606810 : ℝ) ≤ ((Nat.choose 38 3 : ℝ) * (Nat.choose 35 3 : ℝ)) / 2
  rw [choose_38_3, choose_35_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
