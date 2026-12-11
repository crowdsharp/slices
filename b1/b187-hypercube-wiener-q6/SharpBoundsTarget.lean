import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_6 Wiener Distance Index W(Q_6) (dim d = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((6 * 2 ^ (2 * 6 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (6144) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
