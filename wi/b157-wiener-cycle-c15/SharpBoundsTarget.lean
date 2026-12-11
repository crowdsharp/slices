import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_15) (cycle C_15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((7 * (7 + 1) * (2 * 7 + 1)) / 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (420) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
