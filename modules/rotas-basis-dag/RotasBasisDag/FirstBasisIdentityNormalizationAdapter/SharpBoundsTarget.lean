import RotasBasisDag.Specs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Classical

namespace RotasBasisDag.FirstBasisIdentityNormalizationAdapter


theorem first_basis_id_norm_rota_ok : RotasBasisDag.Specs.FirstBasisIdentityNormalizationAdapterSpec := by
  intro n hn hNorm B hB
  classical
  let first : Fin n := ⟨0, by omega⟩
  let M : Matrix (Fin n) (Fin n) ℝ := B first
  let P := M⁻¹
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (hB first)
  have hMP : M * P = 1 := Matrix.mul_nonsing_inv M hM
  have hP : P.det ≠ 0 := by
    intro hzero
    have hdet := congrArg Matrix.det hMP
    rw [Matrix.det_mul, Matrix.det_one, hzero, mul_zero] at hdet
    exact zero_ne_one hdet
  let Bmat (r : Fin n) : Matrix (Fin n) (Fin n) ℝ := B r
  let C (r : Fin n) : Matrix (Fin n) (Fin n) ℝ := Bmat r * P
  have hC (r : Fin n) : (C r).det ≠ 0 := by
    change (Bmat r * P).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero (hB r) hP
  obtain ⟨σ, hσ⟩ := hNorm C (by
    intro r i j hr
    have er : r = first := Fin.ext hr
    subst r
    change (M * P) i j = _
    rw [hMP, Matrix.one_apply]) hC
  refine ⟨σ, fun c hc => ?_⟩
  let T : Matrix (Fin n) (Fin n) ℝ := fun r j => B r (σ r c) j
  have htrans : (fun r j => C r (σ r c) j : Matrix (Fin n) (Fin n) ℝ) = T * P := by
    ext r j
    rfl
  exact hσ c (by rw [htrans, Matrix.det_mul]; exact mul_eq_zero.mpr (Or.inl hc))

end RotasBasisDag.FirstBasisIdentityNormalizationAdapter
