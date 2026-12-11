import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Gear Graph G_n Second Zagreb Index M₂(G_n) at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (3 * ((19 : ℝ) ^ 2) + 12 * (19 : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1311) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
