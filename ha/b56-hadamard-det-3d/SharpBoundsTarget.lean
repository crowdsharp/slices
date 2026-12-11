import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hadamard's Determinant Inequality in dimension `3`:
    `(det A)² ≤ C · ∏ i, ∑ j, (A i j)²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
    (A.det) ^ 2 ≤ C * ∏ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

end SharpBounds

namespace SharpBounds
private theorem row_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, (A i j)^2 := by
  classical
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  let o := b.toBasis.orientation
  have hh := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust b rfl, Module.Basis.det_apply] at hh
  have he : b.toBasis.toMatrix v = A.transpose := by ext i j; rfl
  rw [he, Matrix.det_transpose] at hh
  have hs := (sq_le_sq₀ (abs_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg (v i)))).2 hh
  rw [sq_abs, ← Finset.prod_pow] at hs
  simpa only [EuclideanSpace.real_norm_sq_eq] using hs

theorem target_bound : target_pred (1) := by
  intro A
  simpa only [one_mul] using row_bound _ A
end SharpBounds

#print axioms SharpBounds.target_bound
