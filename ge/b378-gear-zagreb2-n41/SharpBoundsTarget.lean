import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Gear Graph G_n Second Zagreb Index M₂(G_n) at n = 41 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (3 * ((41 : ℝ) ^ 2) + 12 * (41 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (5535 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
