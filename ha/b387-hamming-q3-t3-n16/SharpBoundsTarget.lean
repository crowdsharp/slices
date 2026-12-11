import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 3-ary Radius-3 Hamming Ball V_3(16, 3) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (2 : ℝ) * (16 : ℝ) + ((2 : ℝ) ^ 2) * ((Nat.choose 16 2) : ℝ) + ((2 : ℝ) ^ 3) * ((Nat.choose 16 3) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4993) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
