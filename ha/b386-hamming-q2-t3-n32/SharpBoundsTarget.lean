import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 2-ary Radius-3 Hamming Ball V_2(32, 3) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (1 : ℝ) * (32 : ℝ) + ((1 : ℝ) ^ 2) * ((Nat.choose 32 2) : ℝ) + ((1 : ℝ) ^ 3) * ((Nat.choose 32 3) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_value : 1 + (1 : ℝ) * (32 : ℝ) + ((1 : ℝ)^2) * ((Nat.choose 32 2) : ℝ) + ((1 : ℝ)^3) * ((Nat.choose 32 3) : ℝ) = (5489 : ℝ) := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (5489 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (5489 : ℝ) := by
  simpa only [target_pred, exact_value] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
