import TwinJacobsthal.Pass111Explicit

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass113
open Goldbach.ArithmeticSupports Pass110 Pass111
noncomputable section

/-- A closed bound for the actual finite Selberg remainder at the upper level. -/
theorem top_remainder_power {z : ℝ} (hz : 19 ≤ z) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) ≤
      2*z^23*(Real.log z)^2 := by
  have hz0 : 0 ≤ z := by linarith
  have hw : 1 ≤ z^11 := one_le_pow₀ (by linarith : 1 ≤ z)
  have hsum : (z^11+1)^2 ≤ 4*(z^11)^2 := by nlinarith only [hw]
  have hk : (z-2)*(z^11+1)^2 ≤ 4*z^23 := by
    have h1 := mul_le_mul_of_nonneg_right (show z-2 ≤ z by linarith)
      (sq_nonneg (z^11+1))
    have h2 := mul_le_mul_of_nonneg_left hsum hz0
    nlinarith only [h1,h2]
  have hv : 1/sieveV z-1 ≤ (Real.log z)^2/2 := by
    linarith only [reciprocal_V_upper hz]
  have hK : 0 ≤ (z-2)*(z^11+1)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hv hK
  have h2 := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (Real.log z)^2/2 by positivity)
  have h := top_remainder_bound hz
  nlinarith only [h,h1,h2]

/-- Dividing the remainder by the sieve density costs at most two logarithms. -/
theorem normalized_top_remainder {z : ℝ} (hz : 19 ≤ z) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ)/sieveV z ≤
      z^23*(Real.log z)^4 := by
  have h1 := div_le_div_of_nonneg_right (top_remainder_power hz) (sieveV_pos z).le
  have h2 := mul_le_mul_of_nonneg_left (reciprocal_V_upper hz)
    (show 0 ≤ 2*z^23*(Real.log z)^2 by positivity)
  calc
    _ ≤ (2*z^23*(Real.log z)^2)/sieveV z := h1
    _ = (2*z^23*(Real.log z)^2)*(1/sieveV z) := by ring
    _ ≤ (2*z^23*(Real.log z)^2)*((Real.log z)^2/2) := h2
    _ = _ := by ring

end
end TwinJacobsthal.Pass113
