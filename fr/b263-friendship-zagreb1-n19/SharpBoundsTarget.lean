import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Friendship Graph F_n First Zagreb Index M₁(F_n) at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((19 : ℝ) ^ 2) + 8 * (19 : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1596) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
