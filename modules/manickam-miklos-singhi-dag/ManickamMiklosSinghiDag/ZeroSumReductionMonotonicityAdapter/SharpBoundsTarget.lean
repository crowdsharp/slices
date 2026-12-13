import ManickamMiklosSinghiDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

namespace ManickamMiklosSinghiDag.ZeroSumReductionMonotonicityAdapter

open ManickamMiklosSinghiDag.Specs

theorem zero_sum_reduction_mms_ok : ZeroSumReductionMonotonicityAdapterSpec := by
  classical
  intro zero n k x hk hnk hsum
  let μ : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hμ : 0 ≤ μ := div_nonneg hsum hn.le
  let y (i : Fin n) := x i - μ
  have hy : (∑ i : Fin n, y i) = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, μ]
    rw [mul_div_cancel₀ _ hn.ne', sub_self]
  have hcount := zero n k y hk hnk hy
  exact hcount.trans (Finset.card_le_card fun S hS =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.trans
      (Finset.sum_le_sum fun i _ => sub_le_self (x i) hμ)⟩)

#print axioms zero_sum_reduction_mms_ok

end ManickamMiklosSinghiDag.ZeroSumReductionMonotonicityAdapter
