import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Prism Graph Y_n Second Zagreb Index M₂(Y_n) at n = 39 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (27 * (39 : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1053 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
