import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_11 Wiener Distance Index W(Q_11) (dim d = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((11 * 2 ^ (2 * 11 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (11534336) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
