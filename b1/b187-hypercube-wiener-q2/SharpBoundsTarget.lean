import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_2 Wiener Distance Index W(Q_2) (dim d = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 * 2 ^ (2 * 2 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
