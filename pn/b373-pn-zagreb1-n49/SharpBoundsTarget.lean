import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Graph P_n First Zagreb Index M₁(P_n) at n = 49 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * (49 : ℝ) - 6)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (190 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
