import Subcubic.Wheel210DenominatorMajorant
import Subcubic.Wheel210EulerBound
import Subcubic.Wheel210DenominatorBounds

/-! The manuscript's full-J upper bound for every real W >= 1. -/
namespace Subcubic.Wheel210

theorem fullSelbergDenominator_upper {W : ℝ} (hW : 1 ≤ W) :
    fullSelbergDenominator W ≤
      (10333/10000 : ℝ)*(8/35)*(Real.log W+35/8) := by
  have h0 : 0 ≤ W := by linarith
  have hp := wheelEuler_product_upper (wheelPrimeSupport W)
    (fun _ h => wheelPrimeSupport_prime_large h0 h)
  have hh := coprimeHarmonic210_upper hW
  have hj := fullSelbergDenominator_le_harmonic_product h0
  have hprod := mul_le_mul_of_nonneg_left hp.le (coprimeHarmonic_nonneg 210 W)
  have hH := mul_le_mul_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 10333/10000)
  exact (hj.trans hprod).trans (by nlinarith only [hH])

theorem selbergDenominator_upper {W z : ℝ} (hW : 1 ≤ W) :
    selbergDenominator W z ≤
      (10333/10000 : ℝ)*(8/35)*(Real.log W+35/8) :=
  (selbergDenominator_le_full W z).trans (fullSelbergDenominator_upper hW)

end Subcubic.Wheel210
