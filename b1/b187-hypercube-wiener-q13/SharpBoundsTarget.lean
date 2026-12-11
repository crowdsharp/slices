import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_13 Wiener Distance Index W(Q_13) (dim d = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((13 * 2 ^ (2 * 13 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (218103808) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
