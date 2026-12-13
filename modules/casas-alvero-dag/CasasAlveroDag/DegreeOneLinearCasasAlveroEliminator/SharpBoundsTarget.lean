import CasasAlveroDag.Specs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CasasAlveroDag.DegreeOneLinearCasasAlveroEliminator


theorem deg1_casas_alvero_ok : CasasAlveroDag.Specs.DegreeOneLinearCasasAlveroEliminatorSpec := by
  intro P hP
  obtain ⟨c, hc, b, he⟩ := Polynomial.natDegree_eq_one.mp hP
  refine ⟨-b / c, c, hc, ?_⟩
  rw [← he, pow_one, mul_sub, ← Polynomial.C_mul]
  have h : c * (-b / c) = -b := by
    field_simp
  rw [h, Polynomial.C_neg, sub_neg_eq_add]

end CasasAlveroDag.DegreeOneLinearCasasAlveroEliminator
