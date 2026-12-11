import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Prism Graph Y_n First Zagreb Index M₁(Y_n) at n = 15 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (18 * (15 : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (270) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
