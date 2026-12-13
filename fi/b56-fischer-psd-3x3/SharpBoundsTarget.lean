import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 3×3 Fischer PSD Determinant Inequality:
    for every 3×3 real symmetric PSD matrix `A`, `det A ≤ C · A 0 0 · (A 1 1 * A 2 2 - A 1 2 ^ 2)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ i j, A i j = A j i) →
    (∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i * A i j * x j) →
    A.det ≤ C * A 0 0 * (A 1 1 * A 2 2 - (A 1 2) ^ 2)

end SharpBounds

namespace SharpBounds

private theorem fischer (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ i j, A i j = A j i)
    (h : ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i*A i j*x j) :
    A.det ≤ A 0 0 * (A 1 1*A 2 2-(A 1 2)^2) := by
  have hp := h ![0,A 0 2,-A 0 1]
  simp [Fin.sum_univ_succ,hs 2 1] at hp
  rw [Matrix.det_fin_three,hs 1 0,hs 2 0,hs 2 1]
  nlinarith only [hp]

theorem target_bound : target_pred (1:ℝ) := by
  intro A hs h
  simpa only [one_mul] using fischer A hs h

end SharpBounds

#print axioms SharpBounds.target_bound
