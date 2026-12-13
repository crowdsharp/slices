import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for General Hadamard Determinant Inequality in `ℝ^{n×n}`:
    `(det A)² ≤ C · ∏ i, ∑ j, (A i j)²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (A.det) ^ 2 ≤ C * ∏ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

end SharpBounds

namespace SharpBounds

open Module
theorem target_bound : target_pred (1:ℝ) := by
  intro n A
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have hV := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b v] at hV
  have hMat : b.toBasis.toMatrix v = A.transpose := by
    ext i j
    simp [Basis.toMatrix_apply,b,v,EuclideanSpace.basisFun_repr]
  rw [Basis.det_apply,hMat,Matrix.det_transpose] at hV
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hV 2
  rw [sq_abs,← Finset.prod_pow] at hSq
  simp only [EuclideanSpace.real_norm_sq_eq] at hSq
  simpa only [one_mul] using hSq

end SharpBounds

#print axioms SharpBounds.target_bound
