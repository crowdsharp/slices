import Pass56ProfileOscillation

namespace TwinBrunSieve.Certificate56
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate54 Certificate55

theorem band_cosine_origin_swap {ell : ℝ} (hell : 0 ≤ ell) :
    (∫ t in (0 : ℝ)..ell, ∫ v in (0 : ℝ)..1, bandProfile v*Real.cos (2*Real.pi*t*v)) =
      ∫ v in (0 : ℝ)..1, ∫ t in (0 : ℝ)..ell, bandProfile v*Real.cos (2*Real.pi*t*v) := by
  have hc : Continuous (fun p : ℝ × ℝ => bandProfile p.2*Real.cos (2*Real.pi*p.1*p.2)) := by
    exact (bandProfile_continuous.comp continuous_snd).mul (by fun_prop)
  have hi : IntegrableOn (fun p : ℝ × ℝ => bandProfile p.2*Real.cos (2*Real.pi*p.1*p.2))
      (Ioc (0 : ℝ) ell ×ˢ Ioc (0 : ℝ) 1) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact
    (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h := integral_integral_swap (μ := volume.restrict (Ioc (0 : ℝ) ell))
    (ν := volume.restrict (Ioc (0 : ℝ) 1))
    (f := fun t v => bandProfile v*Real.cos (2*Real.pi*t*v))
    (by rw [Measure.prod_restrict]; exact hi)
  simp_rw [intervalIntegral.integral_of_le hell,intervalIntegral.integral_of_le zero_le_one]
  exact h

theorem cosine_origin_window (ell v : ℝ) :
    (∫ t in (0 : ℝ)..ell, Real.cos (2*Real.pi*t*v)) = windowSpectrum (2*ell) v/2 := by
  by_cases hv : v = 0
  · subst v; simp [windowSpectrum_zero]
  · have hc : 2*Real.pi*v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hv
    simp_rw [show ∀ t : ℝ, 2*Real.pi*t*v = (2*Real.pi*v)*t by intro t; ring]
    rw [intervalIntegral.integral_comp_mul_left _ hc,integral_cos,
      windowSpectrum_of_ne (2*ell) hv]
    simp only [mul_zero,Real.sin_zero,sub_zero,smul_eq_mul]
    rw [show (2*Real.pi*v)*ell = Real.pi*(2*ell)*v by ring]
    field_simp
    <;> ring
    <;> simp

/-- Connect the regular window integral to the actual sign approximation. -/
theorem profile_window_integral {ell : ℝ} (hell : 0 ≤ ell) :
    (∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*windowSpectrum (2*ell) v) =
      signPrimitive ell/2 := by
  have h : signPrimitive ell = 2*(∫ v in (0 : ℝ)..1,
      vaalerJhatContinuous v*windowSpectrum (2*ell) v) := by
    rw [signPrimitive]
    simp_rw [realKernel_band_integral]
    rw [intervalIntegral.integral_const_mul,band_cosine_origin_swap hell]
    simp_rw [intervalIntegral.integral_const_mul,cosine_origin_window]
    have he : (∫ v in (0 : ℝ)..1, bandProfile v*(windowSpectrum (2*ell) v/2)) =
        (1/2)*(∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*windowSpectrum (2*ell) v) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [bandProfile_eq_profile (by simpa using hv)]
      ring
    rw [he]
    ring
  linarith

theorem mixedPart_double_angle (ell v : ℝ) :
    2*kernelPart ell v*trianglePart ell v = mixedProfile v*windowSpectrum (2*ell) v := by
  by_cases hv : v = 0
  · subst v
    simp [kernelPart,trianglePart,mixedProfile,windowSpectrum_zero]
    ring
  · rw [kernelPart,trianglePart,mixedProfile,windowSpectrum_of_ne ell hv,
      windowSpectrum_of_ne (2*ell) hv,show Real.pi*(2*ell)*v = 2*(Real.pi*ell*v) by ring,
      Real.sin_two_mul]
    ring

theorem mixedPart_split (ell v : ℝ) :
    mixedProfile v*windowSpectrum (2*ell) v =
      vaalerJhatContinuous v*windowSpectrum (2*ell) v-
      (1/Real.pi)*(vaalerJhatContinuous v*Real.sin ((2*Real.pi*ell)*v)) := by
  by_cases hv : v = 0
  · subst v; simp [mixedProfile]
  · rw [mixedProfile,windowSpectrum_of_ne (2*ell) hv,
      show (2*Real.pi*ell)*v = Real.pi*(2*ell)*v by ring]
    field_simp
    <;> ring

theorem mixedEnergy_eq_sign_sub_sine {ell : ℝ} (hell : 0 ≤ ell) :
    mixedEnergy ell = signPrimitive ell/2-
      (1/Real.pi)*(∫ v in (0 : ℝ)..1,
        vaalerJhatContinuous v*Real.sin ((2*Real.pi*ell)*v)) := by
  unfold mixedEnergy
  simp_rw [mixedPart_double_angle,mixedPart_split]
  rw [intervalIntegral.integral_sub
    (profile_intervalIntegrable.mul_continuousOn (windowSpectrum_continuous (2*ell)).continuousOn)
    ((profile_sine_intervalIntegrable (2*Real.pi*ell)).const_mul (1/Real.pi)),
    profile_window_integral hell,intervalIntegral.integral_const_mul]

end TwinBrunSieve.Certificate56
