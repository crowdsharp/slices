import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_13 Average Pairwise Distance (dim d = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((13 * 2 ^ (13 - 1) : ℕ) : ℝ) / ((2 ^ 13 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (53248/8191) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
