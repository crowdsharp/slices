import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 6-Partite Turán Edges t₆(6n) at n = 17 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (15 * ((17 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4335) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
