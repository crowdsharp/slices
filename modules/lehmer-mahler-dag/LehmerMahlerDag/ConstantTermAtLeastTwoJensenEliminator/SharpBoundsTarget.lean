import LehmerMahlerDag.Specs

open scoped Classical

namespace LehmerMahlerDag.ConstantTermAtLeastTwoJensenEliminator


theorem const_ge2_jensen_lehmer_ok : LehmerMahlerDag.Specs.ConstantTermAtLeastTwoJensenEliminatorSpec := by
  intro P _ h
  have H := (P.map (Int.castRingHom ℂ)).norm_coeff_le_choose_mul_mahlerMeasure 0
  rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Polynomial.coeff_map] at H
  change ‖(P.coeff 0 : ℂ)‖ ≤ _ at H
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at H
  exact (by exact_mod_cast h : (2 : ℝ) ≤ ((P.coeff 0).natAbs : ℝ)).trans H

end LehmerMahlerDag.ConstantTermAtLeastTwoJensenEliminator
