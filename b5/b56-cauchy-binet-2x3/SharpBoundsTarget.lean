import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×3 Cauchy–Binet Identity:
    `det(A * Aᵀ) ≤ C · ((A₀₀A₁₁ - A₀₁A₁₀)² + (A₀₀A₁₂ - A₀₂A₁₀)² + (A₀₁A₁₂ - A₀₂A₁₁)²)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 3) ℝ,
    (A * A.transpose).det ≤
      C * ((A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 +
           (A 0 0 * A 1 2 - A 0 2 * A 1 0) ^ 2 +
           (A 0 1 * A 1 2 - A 0 2 * A 1 1) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro A
  apply le_of_eq
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply] <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
