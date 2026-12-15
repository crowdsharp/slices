import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph C_n Forgotten Index F(C_n) at n = 46 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (8 * (46 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (368 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
