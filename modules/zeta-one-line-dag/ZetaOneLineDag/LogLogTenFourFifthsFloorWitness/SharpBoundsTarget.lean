import ZetaOneLineDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace ZetaOneLineDag.LogLogTenFourFifthsFloorWitness

theorem log_log_ten_floor_ok : Specs.LogLogTenFourFifthsFloorWitnessSpec := by
  intro t ht
  have h25 : (9 / 4 : ℝ) ≤ Real.log t := by
    have h10 : Real.log 10 = Real.log (10 / 9) + 2 * Real.log 3 := by
      rw [← show (10 / 9 : ℝ) * 3 ^ (2 : ℕ) = 10 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    have hr := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
    have hlog : Real.log 10 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    linarith [Real.log_three_gt_d9]
  have hratio : Real.log (9 / 4) = 2 * Real.log 3 - 2 * Real.log 2 := by
    rw [← show (3 : ℝ) ^ (2 : ℕ) / 2 ^ (2 : ℕ) = 9 / 4 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hbetter : (4 / 5 : ℝ) ≤ Real.log (9 / 4) := by
    linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  exact hbetter.trans (Real.log_le_log (by norm_num) h25)

#print axioms log_log_ten_floor_ok

end ZetaOneLineDag.LogLogTenFourFifthsFloorWitness
