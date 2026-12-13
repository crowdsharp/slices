import EfronSteinVarianceDag.Specs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

open scoped Classical

namespace EfronSteinVarianceDag.SingleBitQuarterSquareIdentityAdapter


theorem single_bit_quarter_sq_ok : EfronSteinVarianceDag.Specs.SingleBitQuarterSquareIdentityAdapterSpec := by
  intro a b c _ h
  have hs := pow_le_pow_left₀ (abs_nonneg (a-b)) h 2
  rw [sq_abs] at hs
  calc
    _ = (1 / 4 : ℝ) * (a - b)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

end EfronSteinVarianceDag.SingleBitQuarterSquareIdentityAdapter
