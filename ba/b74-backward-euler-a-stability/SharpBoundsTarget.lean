import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Backward Euler A-stability on `z ≤ 0`: `|1 / (1 - z)| ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ z : ℝ, z ≤ 0 → |1 / (1 - z)| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro z hz
  have hd : 0 < 1-z := by linarith only [hz]
  rw [abs_of_nonneg (by positivity), div_le_one hd]
  linarith only [hz]

end SharpBounds

#print axioms SharpBounds.target_bound
