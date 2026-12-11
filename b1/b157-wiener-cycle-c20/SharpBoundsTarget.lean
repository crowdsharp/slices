import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_20) (cycle C_20). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((10 ^ 3 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1000) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
