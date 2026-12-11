import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `2×2` PSD Trace–Determinant AM-GM:
    `det A ≤ C · (tr A / 2)^2` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    (∀ i j, A i j = A j i) →
    (∀ x : Fin 2 → ℝ, 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, x i * A i j * x j) →
    A.det ≤ C * ((∑ i : Fin 2, A i i) / (2 : ℝ)) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro A h _
  simp [Matrix.det_fin_two, Fin.sum_univ_succ, ← h 0 1]
  nlinarith only [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1)]
end SharpBounds

#print axioms SharpBounds.target_bound
