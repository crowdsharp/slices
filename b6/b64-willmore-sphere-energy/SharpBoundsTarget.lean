import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Scale invariance of round-sphere Willmore energy `(1/R)^2 * (4 * π * R^2) ≥ C` for all `R > 0` (`4π ≈ 12.56637`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → C ≤ (1 / R) ^ 2 * (4 * Real.pi * R ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3141592653589793/250000000000000) := by
  intro r hr
  rw [show (1/r)^2*(4*Real.pi*r^2)=4*Real.pi by field_simp [hr.ne']]
  linarith only [Real.pi_gt_d20]
end SharpBounds

#print axioms SharpBounds.target_bound
