import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 7-ary Hamming Ball Volume V_7(16, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (6 : ℝ) * (16 : ℝ) + ((6 : ℝ) ^ 2) * ((Nat.choose 16 2) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4417) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
