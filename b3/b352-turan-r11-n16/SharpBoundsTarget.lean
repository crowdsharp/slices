import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 11-Partite Turán Edges t_11(11n) at n = 16 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((55 : ℝ) * ((16 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (14080) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
