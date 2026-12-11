import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 16-Partite Turán Edges t_16(16n) at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((120 : ℝ) * ((19 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (43320) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
