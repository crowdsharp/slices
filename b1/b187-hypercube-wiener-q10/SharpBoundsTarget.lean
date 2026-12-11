import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_10 Wiener Distance Index W(Q_10) (dim d = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((10 * 2 ^ (2 * 10 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2621440) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
