import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete 13-Partite Turán Edges t_13(13n) at n = 40 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((78 : ℝ) * ((40 : ℝ) ^ 2))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (124800 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
