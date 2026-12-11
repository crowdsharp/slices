import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_12 Wiener Distance Index W(Q_12) (dim d = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((12 * 2 ^ (2 * 12 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (50331648) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
