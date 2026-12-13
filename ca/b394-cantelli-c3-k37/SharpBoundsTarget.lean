import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Scaled Cantelli Tail 1/(1 + 3k²) at k = 37 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((1 : ℝ) / (1 + 3 * ((37 : ℝ) ^ 2))) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 / 4108 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
