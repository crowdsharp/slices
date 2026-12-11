import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_14) (cycle C_14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((7 ^ 3 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (343) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
