import Subcubic.RankinOddRemainder
import Subcubic.MertensRankinEulerProduct

/-! Preserve the Rankin conclusions using only partial Mertens. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem mertens_oddBoard_rankin_remainder_exp (hmertens : PartialMertensInput 100000 (7/25000))
    (m K : ℕ) {z D : ℝ} (hz : 100000 ≤ z) (hD : 1 < D) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D,
      |basicRemainder (oddBoard m K) d|) <
      D^(4/5 : ℝ) * Real.exp (rankinPrimeEnvelope z) := by
  exact (oddBoard_rankin_remainder_product m K hD (by norm_num : (0 : ℝ)<4/5)).trans_le
    (mul_le_mul_of_nonneg_left (mertens_rankin_euler_product_bound hmertens hz)
      (Real.rpow_nonneg (by linarith) _))

theorem mertens_oddBoard_rankin_remainder_pointwise (hmertens : PartialMertensInput 100000 (7/25000))
    (m K : ℕ) {z s : ℝ} (hz : 100000 ≤ z) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|) <
      z^s*Real.exp (rankinLogBound s (Real.log z)) := by
  have hz1 : 1 < z := by linarith
  have h := mertens_oddBoard_rankin_remainder_exp hmertens m K hz (Real.one_lt_rpow hz1 hs)
  rwa [rankin_power_normalization (by linarith : 0 < z) s] at h

theorem mertens_oddBoard_rankin_remainder_ratio (hmertens : PartialMertensInput 100000 (7/25000))
    (m K : ℕ) {z s : ℝ} (hz : 100000 ≤ z) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|)/(z^s) <
      Real.exp (rankinLogBound s (Real.log z)) := by
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < z) s)).mpr
  simpa only [mul_comm] using mertens_oddBoard_rankin_remainder_pointwise hmertens m K hz hs


end Subcubic
