import TwinJacobsthal.Pass114Margin
import TwinJacobsthal.Pass112Family

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass114
open Goldbach.ArithmeticSupports Pass110 Pass112
noncomputable section

theorem envelope_power {z k : ℝ} (hz : 19 ≤ z) (hk : 0 ≤ k) :
    remainderEnvelope z k ≤ 2*z^(2*k+1)*(Real.log z)^2 := by
  have z0 : 0 < z := by linarith
  have hw : 1 ≤ z^k := Real.one_le_rpow (by linarith) hk
  have hsum : (z^k+1)^2 ≤ 4*(z^k)^2 := by nlinarith only [hw]
  have hK : (z-2)*(z^k+1)^2 ≤ 4*z*(z^k)^2 := by
    have h1 := mul_le_mul_of_nonneg_right (show z-2 ≤ z by linarith)
      (sq_nonneg (z^k+1))
    have h2 := mul_le_mul_of_nonneg_left hsum z0.le
    linarith only [h1,h2]
  have hp : z^(2*k+1) = z*(z^k)^2 := by
    rw [Real.rpow_add z0,Real.rpow_one,show 2*k=k*2 by ring,
      Real.rpow_mul z0.le,Real.rpow_two]
    ring
  rw [mul_assoc,←hp] at hK
  have hv : 1/sieveV z-1 ≤ (Real.log z)^2/2 := by
    linarith only [Pass111.reciprocal_V_upper hz]
  have h1 := mul_le_mul_of_nonneg_left hv
    (mul_nonneg (by linarith : 0 ≤ z-2) (sq_nonneg (z^k+1)))
  have h2 := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ (Real.log z)^2/2 by positivity)
  unfold remainderEnvelope
  linarith only [h1,h2]

theorem normalized_envelope {z k : ℝ} (hz : 19 ≤ z) (hk : 0 ≤ k) :
    remainderEnvelope z k/sieveV z ≤ z^(2*k+1)*(Real.log z)^4 := by
  have h1 := div_le_div_of_nonneg_right (envelope_power hz hk) (sieveV_pos z).le
  have h2 := mul_le_mul_of_nonneg_left (Pass111.reciprocal_V_upper hz)
    (show 0 ≤ 2*z^(2*k+1)*(Real.log z)^2 by positivity)
  calc
    _ ≤ (2*z^(2*k+1)*(Real.log z)^2)/sieveV z := h1
    _ = (2*z^(2*k+1)*(Real.log z)^2)*(1/sieveV z) := by ring
    _ ≤ (2*z^(2*k+1)*(Real.log z)^2)*((Real.log z)^2/2) := h2
    _ = _ := by ring

theorem envelope_relative {z k s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hk : 0 ≤ k) (hs : 2*k+101/100 ≤ s) (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    remainderEnvelope z k ≤ (L:ℝ)*sieveV z/1000000 := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have z0 : 0 < z := by linarith
  have hr := normalized_envelope hz19 hk
  have hm := mul_le_mul_of_nonneg_left (million_log_four_le_hundredth hz)
    (Real.rpow_pos_of_pos z0 (2*k+1)).le
  have he : z^(2*k+1)*z^(1/100:ℝ) = z^(2*k+101/100) := by
    rw [←Real.rpow_add z0]
    congr 1
    ring
  rw [he] at hm
  have hp := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ z by linarith) hs
  have hn : remainderEnvelope z k/sieveV z ≤ (L:ℝ)/1000000 := by
    linarith only [hr,hm,hp,hL]
  have h := (div_le_iff₀ (sieveV_pos z)).mp hn
  nlinarith only [h]

theorem remainder_relative {z k s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hk : 0 ≤ k) (hs : 2*k+101/100 ≤ s) (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^k+1):ℝ) ≤
      (L:ℝ)*sieveV z/1000000 := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  exact (remainder_bound hz19).trans (envelope_relative hz hk hs L hL)

end
end TwinJacobsthal.Pass114
