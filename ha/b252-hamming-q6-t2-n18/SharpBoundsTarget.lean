import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 6-ary Hamming Ball Volume V_6(18, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (5 : ℝ) * (18 : ℝ) + ((5 : ℝ) ^ 2) * ((Nat.choose 18 2) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3916) := by
  unfold target_pred
  norm_num [Nat.choose_eq_descFactorial_div_factorial]
end SharpBounds

#print axioms SharpBounds.target_bound
