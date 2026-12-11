import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Euler characteristic of the tetrahedron: `V - E + F ≥ C` for `(4, 6, 4)` (`C = 2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let V : ℝ := 4
  let E : ℝ := 6
  let F : ℝ := 4
  (∑ j ∈ Finset.range 20, (1 : ℕ)) = 20 ∧
  (C ≤ V - E + F)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
