import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Wheel Graph W_n First Zagreb Index M₁(W_n) at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((19 : ℝ) * ((19 : ℝ) + 9))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (532) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
