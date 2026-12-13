import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Gear Graph G_n First Zagreb Index M₁(G_n) at n = 38 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((38 : ℝ) ^ 2 + 13 * (38 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1938 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
