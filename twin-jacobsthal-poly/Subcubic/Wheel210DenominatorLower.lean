import Subcubic.Wheel210HarmonicCertificate
import Subcubic.Wheel210OneLargePrime

/-! An unconditional lower bound for the full wheel-210 denominator on W ≥ 4200.
The smaller manuscript ranges still require separate finite bridges. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem fullSelbergDenominator_lower_large {W : ℝ} (hW : 4200 ≤ W) :
    Real.log W + 249/100 < (35/8 : ℝ)*fullSelbergDenominator W := by
  have hW0 : 0 < W := by linarith
  have ht := coprimeHarmonic_real_tail (Q := 210) (m := 20)
    (by norm_num) hW0 (by norm_num; exact hW)
  rw [unitResidues210_card] at ht
  norm_num only [Nat.cast_ofNat] at ht
  norm_num at ht
  rw [Real.log_div hW0.ne' (by norm_num : (4410 : ℝ) ≠ 0)] at ht
  have hb := harmonicPrefix210_twenty_lower
  have hl := log4410_upper
  have hj := coprimeHarmonic_le_fullSelbergDenominator hW0.le
  linarith

theorem selbergDenominator_lower_large_of_lt {W z : ℝ}
    (hW : 4200 ≤ W) (hWz : W < z) :
    Real.log W + 249/100 < (35/8 : ℝ)*selbergDenominator W z := by
  rw [selbergDenominator_eq_full_of_lt (by linarith : 0 ≤ W) hWz]
  exact fullSelbergDenominator_lower_large hW

theorem selbergDenominator_lower_large_subtraction {W z : ℝ}
    (hW : 4200 ≤ W) (hz : 7 < z) (hWz : W < z^2) :
    Real.log W + 249/100 - (35/8 : ℝ)*
      (∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ))) <
        (35/8 : ℝ)*selbergDenominator W z := by
  rw [selbergDenominator_one_large_prime (by linarith : 0 ≤ W) hz hWz]
  have h := fullSelbergDenominator_lower_large hW
  linarith

end Subcubic.Wheel210
