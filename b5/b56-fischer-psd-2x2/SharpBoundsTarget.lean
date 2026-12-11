import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Fischer PSD Determinant Inequality:
    for symmetric PSD `[[a, b], [b, d]]`, `a d - b² ≤ C · a d` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b d : ℝ, 0 ≤ a → 0 ≤ d → b ^ 2 ≤ a * d → a * d - b ^ 2 ≤ C * (a * d)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro a b d _ _ _
  nlinarith only [sq_nonneg b]
end SharpBounds

#print axioms SharpBounds.target_bound
