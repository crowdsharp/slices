import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Randić Index of Path Graph R(P_13) (n = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((13 - 3 : ℕ) : ℝ) / 2 + Real.sqrt 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (64142135623/10000000000) := by
  have hr : (14142135623/10000000000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num [target_pred] at * <;> linarith
end SharpBounds

#print axioms SharpBounds.target_bound
