import Pass66Slope

namespace TwinBrunSieve.Certificate66
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate58 Certificate59 Certificate60 Certificate61 Certificate62 Certificate64 Certificate65

/-- Extract the constant part of the slope on the right half before bounding the sine integral. -/
theorem slope_sine_upper (k : ℝ) :
    (∫ v in (0 : ℝ)..1, squareCorrectionSlope v * Real.sin (k*v)) ≤
      2*Real.pi^2/3-2 + 2*(∫ v in (1/2 : ℝ)..1, Real.sin (k*v)) := by
  have hs : Continuous (fun v : ℝ => Real.sin (k*v)) := by fun_prop
  have hl := squareCorrectionSlope_integrable_left
  have hr := squareCorrectionSlope_integrable_right
  have hls := hl.mul_continuousOn hs.continuousOn
  have hrs := hr.mul_continuousOn hs.continuousOn
  have hi := hs.intervalIntegrable (μ := volume) (1/2) 1
  have hc := hi.const_mul (2 : ℝ)
  have hu := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1/2) hls hl
    (fun v hv => mul_le_of_le_one_right (squareCorrectionSlope_nonneg ⟨hv.1,by linarith [hv.2]⟩) (Real.sin_le_one _))
  have hv := intervalIntegral.integral_mono_on (by norm_num : (1/2 : ℝ) ≤ 1) hrs
    ((hr.add hc).sub (intervalIntegrable_const (c := (2 : ℝ)))) (fun v hv => by
      change squareCorrectionSlope v * Real.sin (k*v) ≤ squareCorrectionSlope v + 2*Real.sin (k*v) - 2
      nlinarith only [mul_nonneg (sub_nonneg.mpr (squareCorrectionSlope_ge_two_right hv))
        (sub_nonneg.mpr (Real.sin_le_one (k*v)))])
  rw [intervalIntegral.integral_sub (hr.add hc) intervalIntegrable_const,
    intervalIntegral.integral_add hr hc,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hv
  simp only [smul_eq_mul] at hv
  have hm := squareCorrectionSlope_integral
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr] at hm
  rw [← intervalIntegral.integral_add_adjacent_intervals hls hrs]
  linarith only [hu,hv,hm]

/-- The boundary cosine at one cancels against the inverse-cube tail. -/
theorem negative_cosine_upper {k : ℝ} (hk : 0 < k) :
    -(∫ v : ℝ, correctionExtension v * Real.cos (k*v)) ≤ (2*Real.pi^2/3-2)/k+4/k^2 := by
  have hi : k*(∫ v in (1/2 : ℝ)..1, Real.sin (k*v)) = Real.cos (k/2)-Real.cos k := by
    rw [intervalIntegral.integral_comp_mul_left _ hk.ne',integral_sin]
    simp only [mul_one,smul_eq_mul]
    rw [show k*(1/2)=k/2 by ring]
    field_simp
  have hc := correctionExtension_cosine_derivative_identity k
  have ht := inverse_cube_sine_identity k
  have hr := (abs_le.mp (inverse_fourth_cosine_integral_abs_le k)).1
  have hb := mul_le_mul_of_nonneg_left (slope_sine_upper k) hk.le
  apply (le_of_mul_le_mul_left (a := k^2) ?_ (sq_pos_of_pos hk))
  rw [show k^2*((2*Real.pi^2/3-2)/k+4/k^2) = k*(2*Real.pi^2/3-2)+4 by field_simp; ring]
  nlinarith only [hb,hi,ht,hr,Real.cos_le_one (k/2),congrArg (fun t : ℝ => k*t) hc]

theorem kernel_defect_upper {l : ℝ} (hl : 0 < l) :
    (2*kernelEnergy l-l)-(vaalerEnergyConstant-4/3) ≤
    ((2*Real.pi^2/3-2)/(2*Real.pi^3))/l+(1/Real.pi^4)/l^2 := by
  have h := mul_le_mul_of_nonneg_left (negative_cosine_upper (show 0 < 2*Real.pi*l by positivity))
    (show 0 ≤ 1/Real.pi^2 by positivity)
  rw [kernelEnergy_cosine_correction hl.le]
  convert h using 1 <;> ring

end TwinBrunSieve.Certificate66
