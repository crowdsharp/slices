import TwinJacobsthal.Pass183RankinPrimeIndices
import TwinJacobsthal.GQuarterPowerErrorNumerics
import TwinJacobsthal.QExplicitEnvelope

namespace TwinJacobsthal.Pass184
open scoped BigOperators

private theorem exp_four_lower : (50:ℝ) ≤ Real.exp 4 := by
  have h := Real.sum_le_exp_of_nonneg (x:=(4:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem selberg_quarter_power_small {z : ℝ} (hz : 0 < z) (hL : 16 ≤ Real.log z) :
    z^(-(1/4:ℝ)) ≤ 1/50 := by
  have h := Real.exp_le_exp.mpr (show Real.log z*(-(1/4:ℝ)) ≤ -4 by linarith only [hL])
  rw [← Real.rpow_def_of_pos hz,Real.exp_neg] at h
  rw [← one_div] at h
  exact h.trans (one_div_le_one_div_of_le (by norm_num) exp_four_lower)

theorem rankin_selberg_G2_lower {z : ℝ} (hz : 1 ≤ z) (hL : 16 ≤ Real.log z) :
    (6311570/10^8:ℝ)*(Real.log z)^2 ≤ G2 z := by
  have h := (G2_numerical_quarter_power_envelope hz).1
  have he := selberg_quarter_power_small (zero_lt_one.trans_le hz) hL
  have hh := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 408/25)
  linarith only [h,hh,hL]

theorem rankin_selberg_G2_box_lower {z X E : ℝ} (hz : 1 ≤ z) (hX : 0 ≤ X)
    (hlog : X ≤ Real.log z) (hE : z^(-(1/4:ℝ)) ≤ E) :
    (6311570/10^8:ℝ)*X^2+(51636958/10^8)*X+48120/10^5-(408/25)*E ≤ G2 z := by
  have h := (G2_numerical_quarter_power_envelope hz).1
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hlog 2) (by norm_num : (0:ℝ) ≤ 6311570/10^8)
  have h₂ := mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 51636958/10^8)
  have h₃ := mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 408/25)
  linarith only [h,h₁,h₂,h₃]

/-- The Q6/G2 envelope on the full Selberg range used by the Rankin boxes. -/
theorem rankin_selberg_Q6_ratio {z : ℝ} (hz : 1 ≤ z) (hL : 16 ≤ Real.log z) :
    Q6 z/G2 z ≤ 4*z/Real.log z := by
  let L := Real.log z
  have hL' : 16 ≤ L := hL
  have hL₀ : 0 < L := by linarith only [hL']
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hG := rankin_selberg_G2_lower hz hL
  change (6311570/10^8:ℝ)*L^2 ≤ G2 z at hG
  have hG₀ : 0 < G2 z := (show 0 < (6311570/10^8:ℝ)*L^2 by positivity).trans_le hG
  have hQ := Q6_explicit_numerical_envelope hz
  have hr : z^(3/4:ℝ) ≤ z/50 := by
    rw [show (3/4:ℝ) = 1+(-(1/4)) by norm_num,Real.rpow_add hz₀,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (selberg_quarter_power_small hz₀ hL) hz₀.le).trans_eq (by ring)
  have hQr : Q6 z ≤ (22/100:ℝ)*z*L := by
    have ht := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 1911/80)
    have hc : (15085973/100000000:ℝ)*L+(422300/1000000)+(1911/80)/50 ≤ (22/100)*L := by
      linarith only [hL']
    have hh := mul_le_mul_of_nonneg_left hc hz₀.le
    change Q6 z ≤ (15085973/100000000:ℝ)*z*L+(422300/1000000)*z+(1911/80)*z^(3/4:ℝ) at hQ
    nlinarith only [hQ,ht,hh]
  change Q6 z/G2 z ≤ 4*z/L
  apply (div_le_div_iff₀ hG₀ hL₀).mpr
  have h := mul_le_mul_of_nonneg_right hQr hL₀.le
  have hg := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 4*z)
  have hp : 0 ≤ z*L^2 := by positivity
  nlinarith only [h,hg,hp]

end TwinJacobsthal.Pass184
