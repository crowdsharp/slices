import Pass51MajorantBandwidth

namespace TwinBrunSieve.Certificate54
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51

/-- Continuous value at frequency zero is the interval length. -/
noncomputable def windowSpectrum (ell v : ℝ) : ℝ :=
  Function.update (fun u => Real.sin (Real.pi*ell*u)/(Real.pi*u)) 0 ell v

theorem windowSpectrum_zero (ell : ℝ) : windowSpectrum ell 0 = ell := by
  simp [windowSpectrum]

theorem windowSpectrum_of_ne (ell : ℝ) {v : ℝ} (hv : v ≠ 0) :
    windowSpectrum ell v = Real.sin (Real.pi*ell*v)/(Real.pi*v) := by
  simp [windowSpectrum,hv]

theorem windowSpectrum_continuous (ell : ℝ) : Continuous (windowSpectrum ell) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    change ContinuousAt (Function.update (fun u => Real.sin (Real.pi*ell*u)/(Real.pi*u)) 0 ell) 0
    rw [continuousAt_update_same]
    have hd : HasDerivAt (fun u : ℝ => Real.sin (Real.pi*ell*u)) (Real.pi*ell) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.pi*ell)).sin
    have ht : Tendsto (fun u : ℝ => Real.sin (Real.pi*ell*u)/u) (𝓝[≠] 0) (𝓝 (Real.pi*ell)) := by
      simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero
    convert ht.div_const Real.pi using 1
    · funext u
      ring
    · field_simp
  · have hc : ContinuousAt (fun u => Real.sin (Real.pi*ell*u)/(Real.pi*u)) v := by
      fun_prop (disch := exact mul_ne_zero Real.pi_ne_zero hv)
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hv] with u hu
    exact windowSpectrum_of_ne ell hu

theorem windowSpectrum_even (ell v : ℝ) : windowSpectrum ell (-v) = windowSpectrum ell v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [windowSpectrum_of_ne ell (neg_ne_zero.mpr hv),windowSpectrum_of_ne ell hv]
    simp only [mul_neg,Real.sin_neg,neg_div_neg_eq]

theorem windowSpectrum_length_zero (v : ℝ) : windowSpectrum 0 v = 0 := by
  by_cases hv : v = 0
  · simp [hv,windowSpectrum_zero]
  · simp [windowSpectrum_of_ne 0 hv]

theorem cosine_window_integral (ell v : ℝ) :
    (∫ t in (-ell/2)..(ell/2), Real.cos (2*Real.pi*t*v)) = windowSpectrum ell v := by
  by_cases hv : v = 0
  · simp [hv,windowSpectrum_zero]
    ring
  · have hc : 2*Real.pi*v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hv
    simp_rw [show ∀ t : ℝ, 2*Real.pi*t*v = (2*Real.pi*v)*t by intro t; ring]
    rw [intervalIntegral.integral_comp_mul_left _ hc,integral_cos,windowSpectrum_of_ne ell hv]
    rw [show (2*Real.pi*v)*(ell/2) = Real.pi*ell*v by ring,
      show (2*Real.pi*v)*(-ell/2) = -(Real.pi*ell*v) by ring,Real.sin_neg]
    simp only [smul_eq_mul]
    field_simp
    ring

theorem sine_window_integral (ell v : ℝ) :
    (∫ t in (-ell/2)..(ell/2), Real.sin (2*Real.pi*t*v)) = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hc : 2*Real.pi*v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hv
    simp_rw [show ∀ t : ℝ, 2*Real.pi*t*v = (2*Real.pi*v)*t by intro t; ring]
    rw [intervalIntegral.integral_comp_mul_left _ hc,integral_sin]
    rw [show (2*Real.pi*v)*(ell/2) = Real.pi*ell*v by ring,
      show (2*Real.pi*v)*(-ell/2) = -(Real.pi*ell*v) by ring,Real.cos_neg]
    simp

theorem fourierChar_negative_re (t v : ℝ) :
    (Real.fourierChar (-(t*v)) : ℂ).re = Real.cos (2*Real.pi*t*v) := by
  simp [Real.fourierChar_apply,Complex.exp_re,mul_comm,mul_left_comm,mul_assoc]

theorem fourierChar_negative_im (t v : ℝ) :
    (Real.fourierChar (-(t*v)) : ℂ).im = -Real.sin (2*Real.pi*t*v) := by
  simp [Real.fourierChar_apply,Complex.exp_im,mul_comm,mul_left_comm,mul_assoc]

/-- The symmetric interval's exact Fourier factor, including frequency zero. -/
theorem centered_fourierChar_integral {ell : ℝ} (hell : 0 ≤ ell) (v : ℝ) :
    (∫ t in Ioc (-ell/2) (ell/2), (Real.fourierChar (-(t*v)) : ℂ)) =
      (windowSpectrum ell v : ℂ) := by
  have hi : IntegrableOn (fun t : ℝ => (Real.fourierChar (-(t*v)) : ℂ)) (Ioc (-ell/2) (ell/2)) := by
    apply Continuous.integrableOn_Ioc
    fun_prop
  apply Complex.ext
  · change RCLike.re (∫ t in Ioc (-ell/2) (ell/2), (Real.fourierChar (-(t*v)) : ℂ)) = _
    rw [← integral_re hi]
    change (∫ t in Ioc (-ell/2) (ell/2), (Real.fourierChar (-(t*v)) : ℂ).re) = windowSpectrum ell v
    simp only [fourierChar_negative_re]
    rw [← intervalIntegral.integral_of_le (by linarith : -ell/2 ≤ ell/2)]
    exact cosine_window_integral ell v
  · change RCLike.im (∫ t in Ioc (-ell/2) (ell/2), (Real.fourierChar (-(t*v)) : ℂ)) = _
    rw [← integral_im hi]
    change (∫ t in Ioc (-ell/2) (ell/2), (Real.fourierChar (-(t*v)) : ℂ).im) = 0
    simp only [fourierChar_negative_im,integral_neg]
    rw [← intervalIntegral.integral_of_le (by linarith : -ell/2 ≤ ell/2),sine_window_integral]
    simp

end TwinBrunSieve.Certificate54
