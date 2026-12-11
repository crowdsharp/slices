import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_21) (cycle C_21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((10 * (10 + 1) * (2 * 10 + 1)) / 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1155) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
