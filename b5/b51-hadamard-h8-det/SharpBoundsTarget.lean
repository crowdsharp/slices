import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec for maximum `±1` determinant in dimension `8`:
    existence of a matrix `A : Matrix (Fin 8) (Fin 8) ℝ` with entries in `{-1, 1}` and `C ≤ |A.det|`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Matrix (Fin 8) (Fin 8) ℝ,
    (∀ i j : Fin 8, A i j = 1 ∨ A i j = -1) ∧ C ≤ |A.det|

end SharpBounds

namespace SharpBounds
private def A : Matrix (Fin 8) (Fin 8) ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, 1, -1, 1, -1], ![1, 1, -1, -1, 1, 1, -1, -1], ![1, -1, -1, 1, 1, -1, -1, 1], ![1, 1, 1, 1, -1, -1, -1, -1], ![1, -1, 1, -1, -1, 1, -1, 1], ![1, 1, -1, -1, -1, -1, 1, 1], ![1, -1, -1, 1, -1, 1, 1, -1]]
private def L : Matrix (Fin 8) (Fin 8) ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 0, 0], ![1, -1, -1, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0, 0, 0], ![1, -1, 0, 0, -1, 1, 0, 0], ![1, 0, -1, 0, -1, 0, 1, 0], ![-1, 1, 1, -1, 1, -1, -1, 1]]
private def U : Matrix (Fin 8) (Fin 8) ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1], ![0, -2, 0, -2, 0, -2, 0, -2], ![0, 0, -2, -2, 0, 0, -2, -2], ![0, 0, 0, 4, 0, 0, 0, 4], ![0, 0, 0, 0, -2, -2, -2, -2], ![0, 0, 0, 0, 0, 4, 0, 4], ![0, 0, 0, 0, 0, 0, 4, 4], ![0, 0, 0, 0, 0, 0, 0, -8]]

private theorem determinant : A.det = 4096 := by
  have hm : L*A = U := Matrix.ext (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  have hl : L.IsLowerTriangular := by
    have h : ∀ i j : Fin 8, i < j → L i j = 0 := by intro i j; fin_cases i <;> fin_cases j <;> decide
    exact fun i j hij => h i j hij
  have hu : U.IsUpperTriangular := by
    have h : ∀ i j : Fin 8, j < i → U i j = 0 := by intro i j; fin_cases i <;> fin_cases j <;> decide
    exact fun i j hij => h i j hij
  have dl : L.det = 1 := by rw [Matrix.det_of_isLowerTriangular L hl]; decide
  have du : U.det = 4096 := by rw [Matrix.det_of_isUpperTriangular hu]; decide
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul,dl,du] at hd
  omega

theorem target_bound : target_pred (4096) := by
  let f := Int.castRingHom ℝ
  refine ⟨f.mapMatrix A,?_,?_⟩
  · have unit : ∀ i j : Fin 8, A i j = 1 ∨ A i j = -1 := by intro i j; fin_cases i <;> fin_cases j <;> decide
    intro i j
    change f (A i j) = 1 ∨ f (A i j) = -1
    rcases unit i j with h|h <;> simp [h]
  · rw [← f.map_det,determinant]
    norm_num [f]
end SharpBounds

#print axioms SharpBounds.target_bound
