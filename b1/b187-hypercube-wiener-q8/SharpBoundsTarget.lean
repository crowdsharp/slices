import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_8 Wiener Distance Index W(Q_8) (dim d = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((8 * 2 ^ (2 * 8 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (131072) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
