import CasasAlveroDag.Specs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

open scoped Classical

namespace CasasAlveroDag.DegreeTwoQuadraticCasasAlveroEliminator

open Polynomial
open scoped Polynomial

theorem deg2_casas_alvero_ok : CasasAlveroDag.Specs.DegreeTwoQuadraticCasasAlveroEliminatorSpec := by
  intro P hdeg ⟨a, ha, hda⟩
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show P.IsRoot a from ha)
  have hQa : Q.IsRoot a := by
    rw [hQ, Polynomial.derivative_mul] at hda
    simpa [Polynomial.IsRoot, Polynomial.derivative_X_sub_C] using hda
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
  have hP : P = (X - C a) ^ 2 * R := by rw [hQ, hR]; ring
  have hPne : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hRne : R ≠ 0 := by
    intro h
    exact hPne (by simp [hP, h])
  have hRd : R.natDegree = 0 := by
    rw [hP, Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a)) hRne,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  refine ⟨a, R.coeff 0, ?_, ?_⟩
  · intro h
    exact hRne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hRd, h, Polynomial.C_0])
  · rw [hP, Polynomial.eq_C_of_natDegree_eq_zero hRd, mul_comm]
    simp

end CasasAlveroDag.DegreeTwoQuadraticCasasAlveroEliminator
