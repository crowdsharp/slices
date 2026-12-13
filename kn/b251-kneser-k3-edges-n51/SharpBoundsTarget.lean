import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 51 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 51 3) : ℝ) * ((Nat.choose (51 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_51_0 : Nat.choose 51 0 = 1 := Nat.choose_zero_right 51

private theorem choose_51_1 : Nat.choose 51 1 = 51 :=
  chooseStep 51 0 1 51 choose_51_0 (by decide +kernel)

private theorem choose_51_2 : Nat.choose 51 2 = 1275 :=
  chooseStep 51 1 51 1275 choose_51_1 (by decide +kernel)

private theorem choose_51_3 : Nat.choose 51 3 = 20825 :=
  chooseStep 51 2 1275 20825 choose_51_2 (by decide +kernel)

private theorem choose_48_0 : Nat.choose 48 0 = 1 := Nat.choose_zero_right 48

private theorem choose_48_1 : Nat.choose 48 1 = 48 :=
  chooseStep 48 0 1 48 choose_48_0 (by decide +kernel)

private theorem choose_48_2 : Nat.choose 48 2 = 1128 :=
  chooseStep 48 1 48 1128 choose_48_1 (by decide +kernel)

private theorem choose_48_3 : Nat.choose 48 3 = 17296 :=
  chooseStep 48 2 1128 17296 choose_48_2 (by decide +kernel)

theorem target_bound : target_pred (180094600 : ℝ) := by
  change (180094600 : ℝ) ≤ ((Nat.choose 51 3 : ℝ) * (Nat.choose 48 3 : ℝ)) / 2
  rw [choose_51_3, choose_48_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
