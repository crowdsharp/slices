import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- 6-ary Fuss–Catalan Number C^(6)_23 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (6 * 23) 23) : ℝ) / ((5 * 23 + 1) : ℝ))

end SharpBounds

namespace SharpBounds
private theorem exact_value : (((Nat.choose (6 * 23) 23) : ℝ) / ((5 * 23 + 1) : ℝ)) = (788633013814046937478800 : ℝ) := by
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

theorem target_bound : target_pred (788633013814046937478800 : ℝ) := by
  unfold target_pred
  rw [exact_value]

theorem upper_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : C ≤ (788633013814046937478800 : ℝ) := by
  simpa only [target_pred, exact_value] using hc

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
