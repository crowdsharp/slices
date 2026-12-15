import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 12-ary Hamming Ball V_12(40, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (11 : ℝ) * (40 : ℝ) + ((11 : ℝ) ^ 2) * ((Nat.choose 40 2) : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (94821 : ℝ) := by
  have hc : Nat.choose 40 2 = 780 := by
    rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  norm_num [target_pred, hc]

end SharpBounds

#print axioms SharpBounds.target_bound
