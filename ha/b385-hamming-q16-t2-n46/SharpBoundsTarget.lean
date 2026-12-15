import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 16-ary Hamming Ball V_16(46, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (15 : ℝ) * (46 : ℝ) + ((15 : ℝ) ^ 2) * ((Nat.choose 46 2) : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (233566 : ℝ) := by
  have hc : Nat.choose 46 2 = 1035 := by
    rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  norm_num [target_pred, hc]

end SharpBounds

#print axioms SharpBounds.target_bound
