import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Cauchy Interlacing Rayleigh Bound:
    if `x^T A x ≤ M` for all unit vectors `x` in `ℝ^{n+1}`, then every unit vector `y` in `ℝ^n`
    satisfies `y^T A_sub y ≤ C · M` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (M : ℝ),
    0 ≤ M →
    (∀ x : Fin (n + 1) → ℝ, (∑ i, (x i) ^ 2) = 1 → (∑ i, ∑ j, x i * A i j * x j) ≤ M) →
    ∀ y : Fin n → ℝ, (∑ i, (y i) ^ 2) = 1 →
      (∑ i : Fin n, ∑ j : Fin n, y i * A i.castSucc j.castSucc * y j) ≤ C * M

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro n A M hM h y hy
  let x : Fin (n+1) → ℝ := Fin.snoc y 0
  have hx : (∑ i, (x i)^2)=1 := by
    simpa [Fin.sum_univ_castSucc,x] using hy
  have hb := h x hx
  simpa [Fin.sum_univ_castSucc,x] using hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
