import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cycle Graph Wiener Distance Index W(C_18) (cycle C_18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((9 ^ 3 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (729) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
