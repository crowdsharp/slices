import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 40 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 40 3) : ℝ) * ((Nat.choose (40 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_40_0 : Nat.choose 40 0 = 1 := Nat.choose_zero_right 40

private theorem choose_40_1 : Nat.choose 40 1 = 40 :=
  chooseStep 40 0 1 40 choose_40_0 (by decide +kernel)

private theorem choose_40_2 : Nat.choose 40 2 = 780 :=
  chooseStep 40 1 40 780 choose_40_1 (by decide +kernel)

private theorem choose_40_3 : Nat.choose 40 3 = 9880 :=
  chooseStep 40 2 780 9880 choose_40_2 (by decide +kernel)

private theorem choose_37_0 : Nat.choose 37 0 = 1 := Nat.choose_zero_right 37

private theorem choose_37_1 : Nat.choose 37 1 = 37 :=
  chooseStep 37 0 1 37 choose_37_0 (by decide +kernel)

private theorem choose_37_2 : Nat.choose 37 2 = 666 :=
  chooseStep 37 1 37 666 choose_37_1 (by decide +kernel)

private theorem choose_37_3 : Nat.choose 37 3 = 7770 :=
  chooseStep 37 2 666 7770 choose_37_2 (by decide +kernel)

theorem target_bound : target_pred (38383800 : ℝ) := by
  change (38383800 : ℝ) ≤ ((Nat.choose 40 3 : ℝ) * (Nat.choose 37 3 : ℝ)) / 2
  rw [choose_40_3, choose_37_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
