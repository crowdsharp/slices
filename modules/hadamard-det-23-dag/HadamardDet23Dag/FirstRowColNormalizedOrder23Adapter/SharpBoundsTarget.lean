import HadamardDet23Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace HadamardDet23Dag.FirstRowColNormalizedOrder23Adapter


theorem norm_row_col_det23_ok : HadamardDet23Dag.Specs.FirstRowColNormalizedOrder23AdapterSpec := by
  intro normalized M hM
  have signs_mul (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      a * b = 1 ∨ a * b = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have signs_sq (a : ℤ) (h : a = 1 ∨ a = -1) : a * a = 1 := by
    rcases h with rfl | rfl <;> norm_num
  have diag_unit (v : Fin 23 → ℤ) (hv : ∀ i, v i = 1 ∨ v i = -1) :
      |Matrix.det (Matrix.diagonal v)| = 1 := by
    rw [Matrix.det_diagonal, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    rcases hv i with hi | hi <;> simp [hi]
  let col (j : Fin 23) := M 0 j
  let A := M * Matrix.diagonal col
  have hA (i j : Fin 23) : A i j = M i j * col j := Matrix.mul_diagonal col M i j
  have hArow (j : Fin 23) : A 0 j = 1 := by
    rw [hA]
    exact signs_sq _ (hM 0 j)
  have hAsign (i j : Fin 23) : A i j = 1 ∨ A i j = -1 := by
    rw [hA]
    exact signs_mul _ _ (hM i j) (hM 0 j)
  let row (i : Fin 23) := A i 0
  let N := Matrix.diagonal row * A
  have hN (i j : Fin 23) : N i j = row i * A i j := Matrix.diagonal_mul row A i j
  have hrow (j : Fin 23) : N 0 j = 1 := by rw [hN, hArow, show row 0 = 1 from hArow 0, one_mul]
  have hcol (i : Fin 23) : N i 0 = 1 := by
    rw [hN]
    exact signs_sq _ (hAsign i 0)
  have hs (i j : Fin 23) : N i j = 1 ∨ N i j = -1 := by
    rw [hN]
    exact signs_mul _ _ (hAsign i 0) (hAsign i j)
  have hdet : |Matrix.det N| = |Matrix.det M| := by
    simp only [N, A, Matrix.det_mul, abs_mul, diag_unit row (fun i => hAsign i 0),
      diag_unit col (fun j => hM 0 j), one_mul, mul_one]
  rw [← hdet]
  exact normalized N hrow hcol hs

end HadamardDet23Dag.FirstRowColNormalizedOrder23Adapter
