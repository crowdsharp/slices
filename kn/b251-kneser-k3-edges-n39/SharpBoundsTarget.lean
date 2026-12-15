import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 39 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 39 3) : ℝ) * ((Nat.choose (39 - 3) 3) : ℝ) / 2)

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_39_0 : Nat.choose 39 0 = 1 := Nat.choose_zero_right 39

private theorem choose_39_1 : Nat.choose 39 1 = 39 :=
  chooseStep 39 0 1 39 choose_39_0 (by decide +kernel)

private theorem choose_39_2 : Nat.choose 39 2 = 741 :=
  chooseStep 39 1 39 741 choose_39_1 (by decide +kernel)

private theorem choose_39_3 : Nat.choose 39 3 = 9139 :=
  chooseStep 39 2 741 9139 choose_39_2 (by decide +kernel)

private theorem choose_36_0 : Nat.choose 36 0 = 1 := Nat.choose_zero_right 36

private theorem choose_36_1 : Nat.choose 36 1 = 36 :=
  chooseStep 36 0 1 36 choose_36_0 (by decide +kernel)

private theorem choose_36_2 : Nat.choose 36 2 = 630 :=
  chooseStep 36 1 36 630 choose_36_1 (by decide +kernel)

private theorem choose_36_3 : Nat.choose 36 3 = 7140 :=
  chooseStep 36 2 630 7140 choose_36_2 (by decide +kernel)

theorem target_bound : target_pred (32626230 : ℝ) := by
  change (32626230 : ℝ) ≤ ((Nat.choose 39 3 : ℝ) * (Nat.choose 36 3 : ℝ)) / 2
  rw [choose_39_3, choose_36_3]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
