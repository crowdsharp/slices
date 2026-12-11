import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_6 Average Pairwise Distance (dim d = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((6 * 2 ^ (6 - 1) : ℕ) : ℝ) / ((2 ^ 6 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (64/21) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
