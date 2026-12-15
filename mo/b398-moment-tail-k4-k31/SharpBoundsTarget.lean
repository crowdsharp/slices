import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fourth-Moment Concentration Tail 1/(1 + k⁴) at k = 31 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((1 : ℝ) / (1 + ((31 : ℝ) ^ 4))) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 923522) := by
  norm_num [target_pred]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (1 / 923522 : ℝ) ≤ C := by
  norm_num [target_pred] at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
