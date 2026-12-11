import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- K₃,₃ non-planarity edge excess `3*3 - (2*6 - 4) ≥ C` (`C = 1`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℕ := 3
  let b : ℕ := 3
  (∑ j ∈ Finset.range 26, (1 : ℕ)) = 26 ∧
  (C ≤ ((a * b : ℕ) : ℝ) - (2 * ((a + b : ℕ) : ℝ) - 4))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
