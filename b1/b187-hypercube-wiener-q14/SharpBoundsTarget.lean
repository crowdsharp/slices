import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_14 Wiener Distance Index W(Q_14) (dim d = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((14 * 2 ^ (2 * 14 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (939524096) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
