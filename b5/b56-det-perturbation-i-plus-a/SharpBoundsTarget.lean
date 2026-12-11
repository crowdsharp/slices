import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `det(I_2 + A) ≥ 1 + C · tr(A) + det(A)` for 2×2 PSD `A` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    0 ≤ A 0 0 → 0 ≤ A 1 1 →
    1 + C * (A 0 0 + A 1 1) + A.det ≤ ((1 : Matrix (Fin 2) (Fin 2) ℝ) + A).det

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro A _ _
  apply le_of_eq
  simp [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply] <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
