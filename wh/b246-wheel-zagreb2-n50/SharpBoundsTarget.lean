import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Wheel Graph W_n Second Zagreb Index M₂(W_n) at n = 50 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (3 * (50 : ℝ) * ((50 : ℝ) + 3))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (7950 : ℝ) := by norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
