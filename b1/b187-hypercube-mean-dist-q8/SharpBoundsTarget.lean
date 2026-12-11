import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_8 Average Pairwise Distance (dim d = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((8 * 2 ^ (8 - 1) : ℕ) : ℝ) / ((2 ^ 8 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1024/255) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
