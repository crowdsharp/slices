import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_27) (cycle C_27). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((13 * (13 + 1) * (2 * 13 + 1)) / 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2457) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
