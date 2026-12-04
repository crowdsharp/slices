import Pass51TriangleProfile

namespace TwinBrunSieve.Certificate51
open Set MeasureTheory Filter Topology ComplexConjugate
open scoped FourierTransform
open Certificate48 Certificate49 Certificate50

theorem triangle_fourier_inverse_eq : 𝓕⁻ triangleSpectrum = 𝓕 triangleSpectrum := by
  rw [Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]
  simp only [triangleSpectrum_even]

theorem triangle_fourier_conj (x : ℝ) : conj (𝓕 triangleSpectrum x) = 𝓕 triangleSpectrum x := by
  have h : conj (𝓕⁻ triangleSpectrum x) = 𝓕 triangleSpectrum x := by
    rw [Real.fourierIntegralInv_eq',Real.fourierIntegral_eq',← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with v
    simp [smul_eq_mul,← Complex.exp_conj,triangleSpectrum,mul_neg,neg_mul,map_ofNat]
  simpa only [triangle_fourier_inverse_eq] using h

theorem triangle_fourier_im (x : ℝ) : (𝓕 triangleSpectrum x).im = 0 := by
  have h := congrArg Complex.im (triangle_fourier_conj x)
  simp only [Complex.conj_im] at h
  linarith

theorem triangle_fourier_re (x : ℝ) :
    (𝓕 triangleSpectrum x).re = ∫ v : ℝ, triangleProfile v*Real.cos (2*Real.pi*x*v) := by
  have hi := (Real.fourierIntegral_convergent_iff (f := triangleSpectrum) x).mpr triangleSpectrum_integrable
  rw [Real.fourierIntegral_eq]
  change RCLike.re (∫ v : ℝ, Real.fourierChar (-inner v x) • triangleSpectrum v) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards [] with v
  simp [Circle.smul_def,Real.fourierChar_apply,triangleSpectrum,Complex.exp_re,
    mul_comm,mul_left_comm,mul_assoc]

theorem triangle_fourier_half (x : ℝ) :
    (𝓕 triangleSpectrum x).re = 2*∫ v in (0 : ℝ)..1, (1-v)*Real.cos (2*Real.pi*x*v) := by
  let f : ℝ → ℝ := fun v => triangleProfile v*Real.cos (2*Real.pi*x*v)
  have hc : Continuous f := triangleProfile_continuous.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have he (v : ℝ) : f (-v) = f v := by
    simp [f,triangleProfile_even,mul_neg,Real.cos_neg]
  have hs : Function.support f ⊆ Ioc (-1 : ℝ) 1 :=
    (Function.support_mul_subset_left _ _).trans triangleProfile_support_subset
  rw [triangle_fourier_re,integral_even_unit_band hc he hs]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only [f]
  rw [triangleProfile_eq_linear (by simpa only [uIcc_of_le zero_le_one] using hv)]

theorem triangle_fourier_eq_sinc (x : ℝ) : 𝓕 triangleSpectrum x = (sincSquare x : ℂ) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    by_cases hx : x = 0
    · subst x
      rw [triangle_fourier_re,sincSquare_zero]
      simpa using triangleProfile_integral
    · rw [triangle_fourier_half,weighted_cosine_frequency_integral
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx),sincSquare_of_ne hx]
      have hc : 1-Real.cos (2*Real.pi*x) = 2*(Real.sin (Real.pi*x))^2 := by
        rw [show 2*Real.pi*x = 2*(Real.pi*x) by ring,Real.cos_two_mul']
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi*x)]
      rw [hc]
      field_simp
      ring
  · simp [triangle_fourier_im]

/-- The actual squared-sinc correction has the triangular Fourier profile. -/
theorem fourier_sincSquare : 𝓕 (fun x : ℝ => (sincSquare x : ℂ)) = triangleSpectrum := by
  have he : 𝓕 triangleSpectrum = fun x : ℝ => (sincSquare x : ℂ) := funext triangle_fourier_eq_sinc
  have hi : Integrable (𝓕 triangleSpectrum) := by
    rw [he]
    exact sincSquare_integrable.ofReal
  have h := triangleSpectrum_continuous.fourier_inversion_inv triangleSpectrum_integrable hi
  rwa [triangle_fourier_inverse_eq,he] at h

theorem sincSquare_integral : (∫ x : ℝ, sincSquare x) = 1 := by
  have h := congrFun fourier_sincSquare 0
  rw [Real.fourierIntegral_eq] at h
  have h' : Complex.ofReal (∫ x : ℝ, sincSquare x) = 1 := by
    simpa [triangleSpectrum_zero,integral_complex_ofReal] using h
  simpa only [Complex.ofReal_re,Complex.one_re] using congrArg Complex.re h'

end TwinBrunSieve.Certificate51
