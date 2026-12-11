import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_2 Average Pairwise Distance (dim d = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 * 2 ^ (2 - 1) : ℕ) : ℝ) / ((2 ^ 2 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4/3) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
