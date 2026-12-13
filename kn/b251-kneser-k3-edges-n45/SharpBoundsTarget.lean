import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 45 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 45 3) : ℝ) * ((Nat.choose (45 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_45_0 : Nat.choose 45 0 = 1 := Nat.choose_zero_right 45

private theorem choose_45_1 : Nat.choose 45 1 = 45 :=
  chooseStep 45 0 1 45 choose_45_0 (by decide +kernel)

private theorem choose_45_2 : Nat.choose 45 2 = 990 :=
  chooseStep 45 1 45 990 choose_45_1 (by decide +kernel)

private theorem choose_45_3 : Nat.choose 45 3 = 14190 :=
  chooseStep 45 2 990 14190 choose_45_2 (by decide +kernel)

private theorem choose_42_0 : Nat.choose 42 0 = 1 := Nat.choose_zero_right 42

private theorem choose_42_1 : Nat.choose 42 1 = 42 :=
  chooseStep 42 0 1 42 choose_42_0 (by decide +kernel)

private theorem choose_42_2 : Nat.choose 42 2 = 861 :=
  chooseStep 42 1 42 861 choose_42_1 (by decide +kernel)

private theorem choose_42_3 : Nat.choose 42 3 = 11480 :=
  chooseStep 42 2 861 11480 choose_42_2 (by decide +kernel)

theorem target_bound : target_pred (81450600 : ℝ) := by
  change (81450600 : ℝ) ≤ ((Nat.choose 45 3 : ℝ) * (Nat.choose 42 3 : ℝ)) / 2
  rw [choose_45_3, choose_42_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
