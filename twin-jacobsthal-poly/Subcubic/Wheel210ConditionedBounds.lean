import Subcubic.Wheel210SubtractionBound
import Subcubic.Wheel210UpsilonBound

/-! Analytic lower bounds for the conditioned denominator and actual sieve.
The published V=5 reciprocal-prime and weighted-summation inputs stay explicit. -/
namespace Subcubic.Wheel210
open Oppermann
open scoped BigOperators

noncomputable def analyticSubtractionLoss (W z : ℝ) : ℝ :=
  if W < z then 0 else subtractionBudget W z 5

theorem selbergDenominator_analytic_lower_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ}
    (hW : 121 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2) :
    Real.log W+249/100-analyticSubtractionLoss W z < (35/8:ℝ)*selbergDenominator W z := by
  by_cases h : W < z
  · simpa only [analyticSubtractionLoss, if_pos h, sub_zero] using
      selbergDenominator_lower_249_of_lt hW h
  · rw [analyticSubtractionLoss, if_neg h]
    have hl := selbergDenominator_lower_249_subtraction hW (by linarith : 7 < z) hWz
    have hu := large_prime_subtraction_upper hgreaves hprime hz (le_of_not_gt h)
    linarith

theorem selbergDenominator_analytic_lower_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ}
    (hW : 15 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2) :
    Real.log W+117/50-analyticSubtractionLoss W z < (35/8:ℝ)*selbergDenominator W z := by
  by_cases h : W < z
  · simpa only [analyticSubtractionLoss, if_pos h, sub_zero] using
      selbergDenominator_lower_234_of_lt hW h
  · rw [analyticSubtractionLoss, if_neg h]
    have hl := selbergDenominator_lower_234_subtraction hW (by linarith : 7 < z) hWz
    have hu := large_prime_subtraction_upper hgreaves hprime hz (le_of_not_gt h)
    linarith

theorem selbergDenominator_normalized_lower (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ}
    (hz : 100000 ≤ z) (hzW : z ≤ W) (hWz : W < z^2) :
    Real.log W+249/100-normalizedSubtractionBudget (Real.log z) (Real.log W/Real.log z) 5 <
      (35/8:ℝ)*selbergDenominator W z := by
  have h := selbergDenominator_analytic_lower_249 hgreaves hprime (by linarith : 121 ≤ W) hz hWz
  rw [analyticSubtractionLoss, if_neg (not_lt.mpr hzW),
    subtractionBudget_eq_normalized (by linarith : 1 < z) hzW] at h
  exact h

theorem open_interval_selberg_analytic_upper_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 121 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2)
    (hWsq : W^2 = (25/162)*(B-A))
    (hpos : 0 < Real.log W+249/100-analyticSubtractionLoss W z-81/100) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/(Real.log W+249/100-analyticSubtractionLoss W z-81/100) := by
  have hl := selbergDenominator_analytic_lower_249 hgreaves hprime hW hz hWz
  have hs := open_interval_selberg_absorbed_from_cutoff (z := z) hA hab (by linarith : 13 ≤ W) hWsq
  exact hs.trans_le (div_le_div_of_nonneg_left (by linarith : 0 ≤ B-A) hpos (by linarith))

theorem open_interval_selberg_analytic_upper_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 15 ≤ W) (hz : 100000 ≤ z) (hWz : W < z^2)
    (hWsq : W^2 = (25/162)*(B-A))
    (hpos : 0 < Real.log W+117/50-analyticSubtractionLoss W z-81/100) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/(Real.log W+117/50-analyticSubtractionLoss W z-81/100) := by
  have hl := selbergDenominator_analytic_lower_234 hgreaves hprime hW hz hWz
  have hs := open_interval_selberg_absorbed_from_cutoff (z := z) hA hab (by linarith : 13 ≤ W) hWsq
  exact hs.trans_le (div_le_div_of_nonneg_left (by linarith : 0 ≤ B-A) hpos (by linarith))

end Subcubic.Wheel210
