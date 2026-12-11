import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Orientable surface Euler characteristic `b0 - b1 + b2 + 2g ≥ C` with `(1, 2g, 1)` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ g : ℕ, C ≤ ((1 : ℝ) - 2 * (g : ℝ) + 1) + 2 * (g : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  intro g
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
