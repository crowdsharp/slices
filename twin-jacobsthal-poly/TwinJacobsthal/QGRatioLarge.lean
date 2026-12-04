import TwinJacobsthal.QExplicitEnvelope
import TwinJacobsthal.GUniformEnvelope

namespace TwinJacobsthal
noncomputable section

theorem log_lower_4096 {x : ℝ} (hx : 4096≤x) : 8≤Real.log x := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<4096) hx
  have he : Real.log (4096:ℝ)=12*Real.log 2 := by
    rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow]
    norm_num
  rw [he] at h
  linarith [Real.log_two_gt_d9]

theorem three_quarter_power_upper_4096 {x : ℝ} (hx : 4096≤x) :
    x^(3/4:ℝ)≤x/8 := by
  have hx0 : 0<x := by linarith
  have hp := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<4096) hx
    (by norm_num : (-(1/4):ℝ)≤0)
  have he : (4096:ℝ)^(-(1/4:ℝ))=1/8 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤4096),show (4096:ℝ)=8^4 by norm_num]
    have hroot : ((8:ℝ)^4)^(1/4:ℝ)=8 := by
      simpa using Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ)≤8) (by decide : (4:ℕ)≠0)
    rw [hroot]
    norm_num
  rw [he] at hp
  have ht : x^(3/4:ℝ)=x*x^(-(1/4:ℝ)) := by
    rw [show (3/4:ℝ)=1+(-(1/4:ℝ)) by norm_num,Real.rpow_add hx0,Real.rpow_one]
  rw [ht]
  nlinarith

/-- A polynomial comparison with a positive remainder after substituting L=8+t. -/
theorem qg_envelope_polynomial_comparison {L : ℝ} (hL : 8≤L) :
    ((15085973/100000000)*L+422300/1000000+1911/640)*L≤
      5*((6311570/100000000)*L^2+(51636958/100000000)*L+48120/100000-51/50) := by
  nlinarith [sq_nonneg (L-8)]

/-- The entire infinite range follows from the two previously completed envelopes. -/
theorem Q6_log_le_five_mul_G2_large {x : ℝ} (hx : 4096≤x) :
    Q6 x*Real.log x≤5*x*G2 x := by
  have hx1 : 1≤x := by linarith
  have hx0 : 0≤x := by linarith
  have hL := log_lower_4096 hx
  have hl0 : 0≤Real.log x := by linarith
  have hQ := Q6_explicit_numerical_envelope hx1
  have hpow := three_quarter_power_upper_4096 hx
  have hQ' : Q6 x≤x*((15085973/100000000)*Real.log x+422300/1000000+1911/640) := by
    nlinarith
  have hP := (G2_polynomial_rational_bounds hl0 (le_refl (Real.log x)) (le_refl (Real.log x))).1
  have hE := (abs_le.mp (G2_uniform_error_explicit hx1)).1
  have hG : (6311570/100000000)*(Real.log x)^2+(51636958/100000000)*Real.log x+
      48120/100000-51/50≤G2 x := by linarith
  have hc := mul_le_mul_of_nonneg_left (qg_envelope_polynomial_comparison hL) hx0
  have hq := mul_le_mul_of_nonneg_right hQ' hl0
  have hg := mul_le_mul_of_nonneg_left hG (show 0≤5*x by positivity)
  nlinarith

end
end TwinJacobsthal
