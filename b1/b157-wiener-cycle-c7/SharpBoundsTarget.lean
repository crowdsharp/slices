import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_7) (cycle C_7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((3 * (3 + 1) * (2 * 3 + 1)) / 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (42) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
