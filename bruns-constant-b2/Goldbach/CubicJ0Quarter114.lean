import Goldbach.GContour114
import Goldbach.CubicJ0AnalyticTail114

open scoped Topology
open Filter Set

namespace Goldbach.CubicJ0Tail
open ArithmeticSupports TwinJacobsthal

theorem strict_quarter_error {W : ℝ} (hW : 0 < W) :
    |G2 W - G2MainPolynomial W| ≤ (408/25)*W^(-(1/4 : ℝ)) := by
  have hm := mul_le_mul_of_nonneg_right correction_mass_le (Real.rpow_nonneg hW.le (-(1/4:ℝ)))
  linarith [G2_polynomial_error_two_mass hW]

theorem inclusive_quarter_error {W : ℝ} (hW : 0 < W) :
    |J0Inclusive W - G2MainPolynomial W| ≤ (408/25)*W^(-(1/4 : ℝ)) := by
  apply J0Inclusive_error_of_strict hW.le
    (G2MainPolynomial_continuousAt hW.ne').continuousWithinAt
    (continuousAt_const.mul
      (Real.continuousAt_rpow_const W (-(1/4 : ℝ)) (Or.inl hW.ne'))).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact strict_quarter_error (hW.trans hx)

end Goldbach.CubicJ0Tail
