import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_11) (cycle C_11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((5 * (5 + 1) * (2 * 5 + 1)) / 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (165) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
