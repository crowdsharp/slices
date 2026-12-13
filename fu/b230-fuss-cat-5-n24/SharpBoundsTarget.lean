import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 5-ary Fuss–Catalan Number C^(5)_24 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (5 * 24) 24) : ℝ) / ((4 * 24 + 1) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_value : (((Nat.choose (5 * 24) 24) : ℝ) / ((4 * 24 + 1) : ℝ)) = (112084560346867635884175 : ℝ) := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (112084560346867635884175 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : C ≤ (112084560346867635884175 : ℝ) := by
  simpa only [target_pred, exact_value] using hc

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
