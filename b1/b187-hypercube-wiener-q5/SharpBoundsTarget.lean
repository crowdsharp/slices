import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_5 Wiener Distance Index W(Q_5) (dim d = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((5 * 2 ^ (2 * 5 - 2) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1280) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
