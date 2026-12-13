import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) at n = 34 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((34 : ℝ) ^ 3) * ((2 : ℝ) ^ (34 - 1)))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (337618789203968 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
