import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_9 Wiener Distance Index W(Q_9) (dim d = 9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((9 * 2 ^ (2 * 9 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (589824) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
