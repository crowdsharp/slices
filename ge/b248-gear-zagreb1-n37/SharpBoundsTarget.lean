import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Gear Graph G_n First Zagreb Index M₁(G_n) at n = 37 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((37 : ℝ) ^ 2 + 13 * (37 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1850 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
