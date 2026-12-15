import EfronSteinVarianceDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace EfronSteinVarianceDag.PointwiseDifferenceSquareCapAdapter


theorem pointwise_diff_sq_cap_ok : EfronSteinVarianceDag.Specs.PointwiseDifferenceSquareCapAdapterSpec := by
  intro n f c _ h i
  have hn : (2 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcap (x : Fin n → Bool) :
      (f x - f (Function.update x i (!x i)))^2 ≤ (c i)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x i) 2
  calc
    _ ≤ (1 / (2 : ℝ)^n) * (∑ _ : Fin n → Bool, (c i)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hcap x)
        (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

end EfronSteinVarianceDag.PointwiseDifferenceSquareCapAdapter
