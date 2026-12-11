import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Planar graph edge ceiling from Euler's formula: `V - E + F = 2 ∧ 3*F ≤ 2*E → E ≤ C * V - 6` (`C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ V E F : ℝ, 3 ≤ V → V - E + F = 2 → 3 * F ≤ 2 * E → E ≤ C * V - 6

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, ?_⟩
  intro V E F hV h1 h2
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
