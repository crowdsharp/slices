import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Scaled Cantelli Tail 1/(1 + 5k²) at k = 32 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((1 : ℝ) / (1 + 5 * ((32 : ℝ) ^ 2))) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 5121) := by
  norm_num [target_pred]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) :
    (1 / 5121 : ℝ) ≤ C := by
  norm_num [target_pred] at hc ⊢
  exact hc

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
