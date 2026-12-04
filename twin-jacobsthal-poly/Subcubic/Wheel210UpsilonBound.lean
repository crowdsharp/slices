import Subcubic.Wheel210UpsilonMoments
import Subcubic.Wheel210UpsilonFiniteBounds
import Subcubic.Wheel210OneSumSieve

/-! The full Upsilon bound and actual sieve absorption without a numerical premise. -/
namespace Subcubic.Wheel210
open scoped BigOperators
open Oppermann

theorem selbergUpsilon_lt_three_tenths {W : ℝ} (hW : 13 ≤ W) :
    selbergUpsilon W < (3/10:ℝ)*W := by
  by_cases hh : W ≤ 2500
  · exact wheel_finite_upsilon_03 hW hh
  · exact wheelUpsilon_large_lt (by linarith)

theorem conditionedUpsilon_lt_three_tenths {W z : ℝ} (hW : 13 ≤ W) :
    conditionedUpsilon W z < (3/10:ℝ)*W :=
  (conditionedUpsilon_le W z).trans_lt (selbergUpsilon_lt_three_tenths hW)

theorem open_interval_selberg_absorbed_from_cutoff {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 13 ≤ W)
    (hWsq : W^2 = (25/162)*(B-A)) :
    ((siftedSet (openInterval 210 A B) z).card : ℝ) <
      (B-A)/((35/8)*selbergDenominator W z-81/100) := by
  exact open_interval_selberg_absorbed hA hab (by linarith)
    (selbergUpsilon_lt_three_tenths hW).le hWsq

theorem open_interval_one_sum_selberg_absorbed_from_cutoff {A B W z : ℝ}
    (hA : 0 ≤ A) (hab : A < B) (hW : 13 ≤ W) (hz : 7 < z) (hWz : W < z^2)
    (hWsq : W^2 = (25/162)*(B-A)) :
    let J := fullSelbergDenominator W -
      ∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ))
    ((siftedSet (openInterval 210 A B) z).card : ℝ) < (B-A)/((35/8)*J-81/100) := by
  exact open_interval_one_sum_selberg_absorbed hA hab (by linarith) hz hWz
    (selbergUpsilon_lt_three_tenths hW).le hWsq

end Subcubic.Wheel210
