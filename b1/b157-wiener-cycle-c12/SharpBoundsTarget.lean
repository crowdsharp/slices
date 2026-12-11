import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_12) (cycle C_12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((6 ^ 3 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (216) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
