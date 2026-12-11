import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Euler characteristic of `ℂP^n` at `n = 2`: `n + 1 ≥ C` (exact `3`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 2
  (∑ j ∈ Finset.range 7, (1 : ℕ)) = 7 ∧
  (C ≤ ((n + 1 : ℕ) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
