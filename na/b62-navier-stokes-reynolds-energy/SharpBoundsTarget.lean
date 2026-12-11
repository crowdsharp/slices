import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Quadratic viscous dissipation dominance: `u_x^2 + u_y^2 ≥ C * |u_x * u_y|` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ ux uy : ℝ, C * |ux * uy| ≤ ux ^ 2 + uy ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2 : ℝ) := by
  intro a b
  rw [abs_mul]
  nlinarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
