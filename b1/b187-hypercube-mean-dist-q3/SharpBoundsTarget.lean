import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_3 Average Pairwise Distance (dim d = 3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((3 * 2 ^ (3 - 1) : ℕ) : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (12/7) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
