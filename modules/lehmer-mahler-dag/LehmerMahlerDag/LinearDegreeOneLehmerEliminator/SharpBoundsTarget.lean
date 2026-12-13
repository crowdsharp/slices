import LehmerMahlerDag.Specs
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

open scoped Classical

namespace LehmerMahlerDag.LinearDegreeOneLehmerEliminator


theorem linear_deg1_lehmer_ok : LehmerMahlerDag.Specs.LinearDegreeOneLehmerEliminatorSpec := by
  intro P hP hdeg _ ⟨z, hz, hnorm⟩
  have he := hP.eq_X_add_C hdeg
  rw [he, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hz
  have hz' : z = -(P.coeff 0 : ℂ) := eq_neg_of_add_eq_zero_left (by simpa using hz)
  rw [hz', norm_neg, Complex.norm_intCast, ← Int.cast_abs] at hnorm
  have hInt : 1 < |P.coeff 0| := by exact_mod_cast hnorm
  have h2 : (2 : ℝ) ≤ (|(P.coeff 0)| : ℤ) := by exact_mod_cast (show (2 : ℤ) ≤ |P.coeff 0| by omega)
  rw [he, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.mahlerMeasure_X_add_C]
  refine h2.trans ?_
  change (|(P.coeff 0)| : ℤ) ≤ max 1 ‖(P.coeff 0 : ℂ)‖
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact le_max_right _ _

end LehmerMahlerDag.LinearDegreeOneLehmerEliminator
