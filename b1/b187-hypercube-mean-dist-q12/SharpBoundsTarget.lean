import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_12 Average Pairwise Distance (dim d = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((12 * 2 ^ (12 - 1) : ℕ) : ℝ) / ((2 ^ 12 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (8192/1365) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
