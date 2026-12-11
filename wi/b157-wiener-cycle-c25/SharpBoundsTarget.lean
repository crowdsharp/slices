import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_25) (cycle C_25). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((12 * (12 + 1) * (2 * 12 + 1)) / 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1950) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
