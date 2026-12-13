import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 52 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 52 3) : ℝ) * ((Nat.choose (52 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_52_0 : Nat.choose 52 0 = 1 := Nat.choose_zero_right 52

private theorem choose_52_1 : Nat.choose 52 1 = 52 :=
  chooseStep 52 0 1 52 choose_52_0 (by decide +kernel)

private theorem choose_52_2 : Nat.choose 52 2 = 1326 :=
  chooseStep 52 1 52 1326 choose_52_1 (by decide +kernel)

private theorem choose_52_3 : Nat.choose 52 3 = 22100 :=
  chooseStep 52 2 1326 22100 choose_52_2 (by decide +kernel)

private theorem choose_49_0 : Nat.choose 49 0 = 1 := Nat.choose_zero_right 49

private theorem choose_49_1 : Nat.choose 49 1 = 49 :=
  chooseStep 49 0 1 49 choose_49_0 (by decide +kernel)

private theorem choose_49_2 : Nat.choose 49 2 = 1176 :=
  chooseStep 49 1 49 1176 choose_49_1 (by decide +kernel)

private theorem choose_49_3 : Nat.choose 49 3 = 18424 :=
  chooseStep 49 2 1176 18424 choose_49_2 (by decide +kernel)

theorem target_bound : target_pred (203585200 : ℝ) := by
  change (203585200 : ℝ) ≤ ((Nat.choose 52 3 : ℝ) * (Nat.choose 49 3 : ℝ)) / 2
  rw [choose_52_3, choose_49_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
