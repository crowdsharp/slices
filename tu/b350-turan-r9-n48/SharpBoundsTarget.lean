import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 9-Partite Turán Edges t_9(9n) at n = 48 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((36 : ℝ) * ((48 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (82944 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
