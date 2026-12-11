import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_10 Average Pairwise Distance (dim d = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((10 * 2 ^ (10 - 1) : ℕ) : ℝ) / ((2 ^ 10 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5120/1023) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
