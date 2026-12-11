import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Schur Hadamard-Product Inequality:
    for 2×2 PSD `A, B`, `C · det A · det B ≤ det(A ∘ B)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    A 0 1 = A 1 0 → B 0 1 = B 1 0 →
    0 ≤ A 0 0 → 0 ≤ A 1 1 → 0 ≤ A.det →
    0 ≤ B 0 0 → 0 ≤ B 1 1 → 0 ≤ B.det →
    C * A.det * B.det ≤ (A 0 0 * B 0 0) * (A 1 1 * B 1 1) - (A 0 1 * B 0 1) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro A B hA hB ha hd hdet hb he hdet'
  have eA : A.det = A 0 0 * A 1 1 - (A 0 1)^2 := by rw [Matrix.det_fin_two, ← hA, sq]
  have eB : B.det = B 0 0 * B 1 1 - (B 0 1)^2 := by rw [Matrix.det_fin_two, ← hB, sq]
  have ho : A.det * B 0 0 * B 1 1 ≤ (A 0 0*B 0 0)*(A 1 1*B 1 1)-(A 0 1*B 0 1)^2 := by
    rw [eA]
    nlinarith only [mul_nonneg (sq_nonneg (A 0 1)) (show 0 ≤ B 0 0 * B 1 1 - (B 0 1)^2 by linarith only [eB,hdet'])]
  simp only [one_mul]
  exact le_trans (by nlinarith only [mul_nonneg hdet (sq_nonneg (B 0 1)), congrArg (A.det * ·) eB] : A.det * B.det ≤ A.det * B 0 0 * B 1 1) ho
end SharpBounds

#print axioms SharpBounds.target_bound
