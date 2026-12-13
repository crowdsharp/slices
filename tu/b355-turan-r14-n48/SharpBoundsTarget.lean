import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 14-Partite Turán Edges t_14(14n) at n = 48 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((91 : ℝ) * ((48 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (209664 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
