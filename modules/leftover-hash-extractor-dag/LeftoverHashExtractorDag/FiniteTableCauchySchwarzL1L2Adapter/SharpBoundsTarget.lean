import LeftoverHashExtractorDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LeftoverHashExtractorDag.FiniteTableCauchySchwarzL1L2Adapter

open Finset

theorem fin_table_cs_l1_l2_ok : Specs.FiniteTableCauchySchwarzL1L2AdapterSpec := by
  intro S M δ hS _
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin S × Fin M))
    (fun _ => (1 : ℝ)) (fun p => |δ p.1 p.2|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← mul_sum]
  have hk : 0 ≤ (1 : ℝ) / (4 * (S : ℝ) ^ 2) :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg _))
  convert mul_le_mul_of_nonneg_left h hk using 1 <;> field_simp <;> ring

#print axioms fin_table_cs_l1_l2_ok
end LeftoverHashExtractorDag.FiniteTableCauchySchwarzL1L2Adapter
