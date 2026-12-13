import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) at n = 48 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((48 : ℝ) ^ 3) * ((2 : ℝ) ^ (48 - 1)))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (15564440312192434176 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
