import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Gear Graph G_n Second Zagreb Index M₂(G_n) at n = 16 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (3 * ((16 : ℝ) ^ 2) + 12 * (16 : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (960) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
