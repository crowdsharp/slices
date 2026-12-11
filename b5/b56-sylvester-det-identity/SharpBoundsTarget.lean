import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sylvester's Determinant Identity (`2×2`):
    `|det(I + A B) - det(I + B A)| ≤ C` (exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    |((1 : Matrix (Fin 2) (Fin 2) ℝ) + A * B).det -
     ((1 : Matrix (Fin 2) (Fin 2) ℝ) + B * A).det| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := by
  intro A B
  rw [Matrix.det_one_add_mul_comm A B, sub_self, abs_zero]
end SharpBounds

#print axioms SharpBounds.target_bound
