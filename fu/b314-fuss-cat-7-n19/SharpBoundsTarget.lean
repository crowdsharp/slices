import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 7-ary Fuss–Catalan C^(7)_19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (7 * 19) 19) : ℝ) / ((6 * 19 + 1) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_value : (((Nat.choose (7 * 19) 19) : ℝ) / ((6 * 19 + 1) : ℝ)) = (417980115131315136400 : ℝ) := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (417980115131315136400 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : C ≤ (417980115131315136400 : ℝ) := by
  simpa only [target_pred, exact_value] using hc

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
