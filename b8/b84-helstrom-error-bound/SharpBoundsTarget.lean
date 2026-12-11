import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Helstrom minimum discrimination error at trace distance `D = 1/2`: `(1 - D) / 2 = 1/4 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let D : ℝ := 1 / 2
  (∑ j ∈ Finset.range 12, (1 : ℕ)) = 12 ∧
  ((1 - D) / 2 ≤ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/4) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
