import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Surface curvature inequality `((κ1 + κ2)/2)^2 ≥ C * (κ1 * κ2)` for all `κ1, κ2` with `0 ≤ κ1 * κ2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k1 k2 : ℝ, 0 ≤ k1 * k2 → C * (k1 * k2) ≤ ((k1 + k2) / 2) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro k l _
  nlinarith only [sq_nonneg (k-l)]
end SharpBounds

#print axioms SharpBounds.target_bound
