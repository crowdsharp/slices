import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 10-Partite Turán Edges t_10(10n) at n = 2 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((45 : ℝ) * ((2 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (180) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
