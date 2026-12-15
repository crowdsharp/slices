import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Gear Graph G_n First Zagreb Index M₁(G_n) at n = 49 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((49 : ℝ) ^ 2 + 13 * (49 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (3038 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
