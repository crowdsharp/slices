import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Helm Graph H_n Second Zagreb Index M₂(H_n) at n = 14 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((14 : ℝ) ^ 2) + 20 * (14 : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1064) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
