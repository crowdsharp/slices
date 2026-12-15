import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Graph P_n Forgotten Index F(P_n) at n = 44 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (8 * (44 : ℝ) - 14)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (338 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
