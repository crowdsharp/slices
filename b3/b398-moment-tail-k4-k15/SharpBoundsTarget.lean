import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Fourth-Moment Concentration Tail 1/(1 + k⁴) at k = 15 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((1 : ℝ) / (1 + ((15 : ℝ) ^ 4))) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/50626) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
