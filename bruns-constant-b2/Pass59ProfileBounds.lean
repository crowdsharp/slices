import Pass58EffectiveFourier

namespace TwinBrunSieve.Certificate59
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58

theorem pi_le_63_20 : Real.pi ≤ 63/20 := by
  have h := Real.pi_lt_d2
  norm_num at h ⊢
  linarith

theorem pi_sq_lt_ten : Real.pi^2 < 10 := by
  have h := pi_le_63_20
  nlinarith [Real.pi_pos]

theorem vaalerJhatSlope_quarter :
    vaalerJhatSlope (1/4) = 1+Real.pi/2-3*Real.pi^2/8 := by
  have hs : (Real.sin (Real.pi/4))^2 = 1/2 := by
    rw [Real.sin_pi_div_four,div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc : Real.cos (Real.pi/4)/Real.sin (Real.pi/4) = 1 := by
    rw [Real.cos_pi_div_four,Real.sin_pi_div_four]
    exact div_self (by positivity)
  rw [vaalerJhatSlope,show Real.pi*(1/4) = Real.pi/4 by ring,hc,hs]
  ring

theorem slope_ratio_quarter_ge_neg_five : -5 ≤ vaalerJhatSlope (1/4)/(1/4) := by
  rw [vaalerJhatSlope_quarter]
  nlinarith [pi_sq_lt_ten,Real.pi_gt_three]

theorem slope_ratio_ge_neg_five {v : ℝ} (hv : v ∈ Icc (1/4) (1/2)) :
    -5 ≤ vaalerJhatSlope v/v := by
  exact slope_ratio_quarter_ge_neg_five.trans
    (vaalerJhatSlope_div_strictMonoOn.monotoneOn (by norm_num) ⟨by linarith [hv.1],hv.2⟩ hv.1)

theorem profile_le_half_right {v : ℝ} (hv : v ∈ Icc (1/2) 1) :
    vaalerJhatContinuous v ≤ 1/2 := by
  rcases lt_or_eq_of_le hv.2 with hv1|hv1
  · have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.1],hv1⟩
    rw [vaalerJhatContinuous_eq hv']
    have h := vaalerJhatCore_strictAntiOn.antitoneOn (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1) hv' hv.1
    simpa only [vaalerJhatCore_half] using h
  · subst v; rw [vaalerJhatContinuous_one]; norm_num

theorem slope_lower_middle {v : ℝ} (hv : v ∈ Icc (1/2) (3/4)) :
    -5*(1-v) ≤ slopeContinuous v := by
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hw : 1-v ∈ Icc (1/4 : ℝ) (1/2) := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have h := (le_div_iff₀ (by linarith [hv.2] : 0 < 1-v)).mp (slope_ratio_ge_neg_five hw)
  rw [vaalerJhatSlope_reflect] at h
  rwa [slopeContinuous_eq hv']

theorem slope_lower_right {v : ℝ} (hv : v ∈ Ioo (1/2) 1) :
    -(20/3)*(1-v) ≤ slopeContinuous v := by
  have hw : 1-v ∈ Ioc (0 : ℝ) (1/2) := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have h := (le_div_iff₀ hw.1).mp (vaalerJhatSlope_div_lower hw)
  rw [vaalerJhatSlope_reflect] at h
  rw [slopeContinuous_eq ⟨by linarith [hv.1],hv.2⟩]
  have hm := mul_le_mul_of_nonneg_right pi_sq_lt_ten.le hw.1.le
  nlinarith

end TwinBrunSieve.Certificate59
