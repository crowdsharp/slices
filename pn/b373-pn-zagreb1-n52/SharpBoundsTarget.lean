import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Path Graph P_n First Zagreb Index M₁(P_n) at n = 52 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * (52 : ℝ) - 6)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (202 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
