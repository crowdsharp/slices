import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Wheel Graph W_n First Zagreb Index M₁(W_n) at n = 13 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((13 : ℝ) * ((13 : ℝ) + 9))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (286) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
