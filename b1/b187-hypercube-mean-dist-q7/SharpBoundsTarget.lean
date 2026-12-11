import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_7 Average Pairwise Distance (dim d = 7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((7 * 2 ^ (7 - 1) : ℕ) : ℝ) / ((2 ^ 7 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (448/127) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
