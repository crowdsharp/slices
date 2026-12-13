import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 10-Partite Turán Edges t_10(10n) at n = 40 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((45 : ℝ) * ((40 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (72000 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
