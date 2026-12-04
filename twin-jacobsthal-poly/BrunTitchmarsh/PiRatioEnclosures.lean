import BrunTitchmarsh.WheelAsymptoticParameters
import Mathlib.Data.Real.Pi.Bounds

/-! Rational enclosures for ratios with powers of pi in the denominator. -/
namespace BrunTitchmarsh

theorem pi_square_twelve_decimal_bounds :
    (9869604401089/1000000000000 : ℝ) < Real.pi^2 ∧
      Real.pi^2 < 9869604401090/1000000000000 := by
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  have hp := Real.pi_pos
  constructor <;> nlinarith

theorem pi_fourth_twelve_decimal_bounds :
    (97409091034002/1000000000000 : ℝ) < Real.pi^4 ∧
      Real.pi^4 < 97409091034003/1000000000000 := by
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  have hp := Real.pi_pos
  have hs : (314159265358979323846/100000000000000000000 : ℝ)^2 < Real.pi^2 ∧
      Real.pi^2 < (314159265358979323847/100000000000000000000 : ℝ)^2 := by
    constructor <;> nlinarith
  constructor <;> nlinarith [sq_nonneg (Real.pi^2)]

theorem pi_ratio_enclosure {n : ℕ} {a b c L U : ℝ}
    (hpi : a < Real.pi^n ∧ Real.pi^n < b)
    (hL : 0 < L) (hU : 0 < U) (hLc : L*b ≤ c) (hcU : c ≤ U*a) :
    L < c/Real.pi^n ∧ c/Real.pi^n < U := by
  have hp := pow_pos Real.pi_pos n
  constructor
  · apply (lt_div_iff₀ hp).mpr
    nlinarith
  · apply (div_lt_iff₀ hp).mpr
    nlinarith

end BrunTitchmarsh
