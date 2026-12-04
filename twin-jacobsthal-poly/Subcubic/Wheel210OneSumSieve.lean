import Subcubic.Wheel210OneLargePrime
import Subcubic.Wheel210SelbergSieve

/-! Positivity and actual sifted-count bounds using the explicit one-sum
denominator. Numerical estimates for the full J and Upsilon remain separate. -/
namespace Subcubic.Wheel210
open scoped BigOperators
open Oppermann

theorem one_large_prime_denominator_one_le {W z : ℝ}
    (hW : 1 ≤ W) (hz : 7 < z) (hWz : W < z^2) :
    1 ≤ fullSelbergDenominator W -
      ∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ)) := by
  rw [← selbergDenominator_one_large_prime (by linarith : 0 ≤ W) hz hWz]
  exact selbergDenominator_one_le hW

theorem open_interval_one_sum_selberg_upper {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W) (hz : 7 < z) (hWz : W < z^2) :
    let J := fullSelbergDenominator W -
      ∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ))
    ((siftedSet (openInterval 210 A B) z).card : ℝ) ≤
      (8/35)*(B-A)/J + (106/35)*(selbergUpsilon W/J)^2 := by
  dsimp only
  rw [← selbergDenominator_one_large_prime (by linarith : 0 ≤ W) hz hWz]
  exact open_interval_selberg_upper hA hab hW

theorem open_interval_one_sum_selberg_absorbed {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 1 ≤ W) (hz : 7 < z) (hWz : W < z^2)
    (hU : selbergUpsilon W ≤ (3/10)*W) (hWsq : W^2 = (25/162)*(B-A)) :
    let J := fullSelbergDenominator W -
      ∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ))
    ((siftedSet (openInterval 210 A B) z).card : ℝ) < (B-A)/((35/8)*J-81/100) := by
  dsimp only
  rw [← selbergDenominator_one_large_prime (by linarith : 0 ≤ W) hz hWz]
  exact open_interval_selberg_absorbed hA hab hW hU hWsq

end Subcubic.Wheel210
