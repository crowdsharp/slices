import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_19) (cycle C_19). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((9 * (9 + 1) * (2 * 9 + 1)) / 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (855) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
