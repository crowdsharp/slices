import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 15-Partite Turán Edges t_15(15n) at n = 11 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((105 : ℝ) * ((11 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (12705) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
