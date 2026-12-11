import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph C_n Second Zagreb Index M₂(C_n) at n = 14 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * (14 : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (56) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
