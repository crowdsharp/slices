import KantorovichCauchyRevDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KantorovichCauchyRevDag.AmGmQuarterSumSqProductCapAdapter

theorem amgm_quarter_prod_ok : Specs.AmGmQuarterSumSqProductCapAdapterSpec := by
  intro μ m M hm hM
  have h : μ * (M + m - μ) ≤ (M + m) ^ 2 / 4 := by
    nlinarith only [sq_nonneg (2 * μ - (M + m))]
  rw [← mul_div_assoc, mul_assoc (4 : ℝ) m M]
  simpa only [div_div] using div_le_div_of_nonneg_right h (mul_nonneg hm.le hM.le)

#print axioms amgm_quarter_prod_ok
end KantorovichCauchyRevDag.AmGmQuarterSumSqProductCapAdapter
