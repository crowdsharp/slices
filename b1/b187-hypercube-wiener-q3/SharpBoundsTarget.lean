import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_3 Wiener Distance Index W(Q_3) (dim d = 3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((3 * 2 ^ (2 * 3 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (48) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
