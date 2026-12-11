import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Triangle-free planar graph edge ceiling: `V - E + F = 2 ∧ 4*F ≤ 2*E → E ≤ C * V - 4` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ V E F : ℝ, 3 ≤ V → V - E + F = 2 → 4 * F ≤ 2 * E → E ≤ C * V - 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro V E F hV h1 h2
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
