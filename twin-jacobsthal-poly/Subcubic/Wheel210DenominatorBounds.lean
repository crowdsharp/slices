import Subcubic.Wheel210FiniteBounds

/-! Both manuscript lower bounds, at their stated cutoffs, and their
consequences for the conditioned denominator. No numerical tail estimate
is assumed or asserted: the large-prime subtraction remains explicit. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem fullSelbergDenominator_lower_249 {W : ℝ} (hW : 121 ≤ W) :
    Real.log W + 249/100 < (35/8 : ℝ)*fullSelbergDenominator W := by
  by_cases h : 4200 ≤ W
  · exact fullSelbergDenominator_lower_large h
  · exact fullSelbergDenominator_lower_finite_249 hW (by linarith)

theorem fullSelbergDenominator_lower_234 {W : ℝ} (hW : 15 ≤ W) :
    Real.log W + 117/50 < (35/8 : ℝ)*fullSelbergDenominator W := by
  by_cases h : 121 ≤ W
  · have hh := fullSelbergDenominator_lower_249 h
    linarith
  · exact fullSelbergDenominator_lower_finite_234 hW (by linarith)

theorem selbergDenominator_lower_249_of_lt {W z : ℝ}
    (hW : 121 ≤ W) (hWz : W < z) :
    Real.log W + 249/100 < (35/8 : ℝ)*selbergDenominator W z := by
  rw [selbergDenominator_eq_full_of_lt (by linarith : 0 ≤ W) hWz]
  exact fullSelbergDenominator_lower_249 hW

theorem selbergDenominator_lower_234_of_lt {W z : ℝ}
    (hW : 15 ≤ W) (hWz : W < z) :
    Real.log W + 117/50 < (35/8 : ℝ)*selbergDenominator W z := by
  rw [selbergDenominator_eq_full_of_lt (by linarith : 0 ≤ W) hWz]
  exact fullSelbergDenominator_lower_234 hW

theorem selbergDenominator_lower_249_subtraction {W z : ℝ}
    (hW : 121 ≤ W) (hz : 7 < z) (hWz : W < z^2) :
    Real.log W + 249/100 - (35/8 : ℝ)*
      (∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ))) <
        (35/8 : ℝ)*selbergDenominator W z := by
  rw [selbergDenominator_one_large_prime (by linarith : 0 ≤ W) hz hWz]
  have h := fullSelbergDenominator_lower_249 hW
  linarith

theorem selbergDenominator_lower_234_subtraction {W z : ℝ}
    (hW : 15 ≤ W) (hz : 7 < z) (hWz : W < z^2) :
    Real.log W + 117/50 - (35/8 : ℝ)*
      (∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ))) <
        (35/8 : ℝ)*selbergDenominator W z := by
  rw [selbergDenominator_one_large_prime (by linarith : 0 ≤ W) hz hWz]
  have h := fullSelbergDenominator_lower_234 hW
  linarith

end Subcubic.Wheel210
