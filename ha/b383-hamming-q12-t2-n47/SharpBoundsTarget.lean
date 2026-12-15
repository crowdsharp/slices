import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 12-ary Hamming Ball V_12(47, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (11 : ℝ) * (47 : ℝ) + ((11 : ℝ) ^ 2) * ((Nat.choose 47 2) : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (131319 : ℝ) := by
  have hc : Nat.choose 47 2 = 1081 := by
    rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  norm_num [target_pred, hc]

end SharpBounds

#print axioms SharpBounds.target_bound
