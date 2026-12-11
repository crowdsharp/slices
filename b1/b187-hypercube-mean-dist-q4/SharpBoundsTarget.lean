import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_4 Average Pairwise Distance (dim d = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((4 * 2 ^ (4 - 1) : ℕ) : ℝ) / ((2 ^ 4 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (32/15) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
