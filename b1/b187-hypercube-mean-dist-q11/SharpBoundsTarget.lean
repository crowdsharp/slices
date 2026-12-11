import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Hypercube Q_11 Average Pairwise Distance (dim d = 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((11 * 2 ^ (11 - 1) : ℕ) : ℝ) / ((2 ^ 11 - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (11264/2047) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
