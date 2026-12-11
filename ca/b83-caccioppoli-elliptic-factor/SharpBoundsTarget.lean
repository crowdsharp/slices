import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Caccioppoli Young-absorption inequality: `2 * a * b ≤ (1/2) * a^2 + (C / 2) * b^2` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, 2 * a * b ≤ (1 / 2) * a ^ 2 + (C / 2) * b ^ 2

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4) := by
  intro a b
  nlinarith [sq_nonneg (a-2*b)]

end SharpBounds

#print axioms SharpBounds.target_bound
