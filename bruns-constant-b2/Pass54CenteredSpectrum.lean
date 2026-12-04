import Pass54WindowSpectrum

namespace TwinBrunSieve.Certificate54
open Set MeasureTheory Filter Topology
open scoped FourierTransform
open Certificate48 Certificate49 Certificate50 Certificate51

noncomputable def centeredSpectrum (ell v : ℝ) : ℝ :=
  windowSpectrum ell v*bandProfile v+Real.cos (Real.pi*ell*v)*triangleProfile v

theorem centeredSpectrum_continuous (ell : ℝ) : Continuous (centeredSpectrum ell) := by
  exact ((windowSpectrum_continuous ell).mul bandProfile_continuous).add
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul triangleProfile_continuous)

theorem centeredSpectrum_even (ell v : ℝ) : centeredSpectrum ell (-v) = centeredSpectrum ell v := by
  simp [centeredSpectrum,windowSpectrum_even,bandProfile_even,triangleProfile_even,Real.cos_neg]

theorem centeredSpectrum_eq_zero {v : ℝ} (hv : 1 ≤ |v|) (ell : ℝ) :
    centeredSpectrum ell v = 0 := by
  simp [centeredSpectrum,bandProfile_eq_zero hv,triangleProfile_eq_zero hv]

theorem centeredSpectrum_support_subset (ell : ℝ) :
    Function.support (centeredSpectrum ell) ⊆ Ioc (-1 : ℝ) 1 := by
  intro v hv
  have h : |v| < 1 := by
    by_contra h
    exact hv (centeredSpectrum_eq_zero (le_of_not_gt h) ell)
  exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

/-- Exact real formula on the nonsingular positive half-band. -/
theorem centeredSpectrum_interior {v : ℝ} (hv : v ∈ Ioo 0 1) (ell : ℝ) :
    centeredSpectrum ell v =
      vaalerJhatCore v*Real.sin (Real.pi*ell*v)/(Real.pi*v)+
        (1-v)*Real.cos (Real.pi*ell*v) := by
  rw [centeredSpectrum,windowSpectrum_of_ne ell (ne_of_gt hv.1),
    bandProfile_eq_profile ⟨hv.1.le,hv.2.le⟩,vaalerJhatContinuous_eq hv,
    triangleProfile_eq_linear ⟨hv.1.le,hv.2.le⟩]
  ring

theorem centered_phase_sum (ell v : ℝ) :
    ((Real.fourierChar (-((-ell/2)*v)) : ℂ)+
      (Real.fourierChar (-((ell/2)*v)) : ℂ))/2 =
        (Real.cos (Real.pi*ell*v) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.div_ofNat_re,Complex.add_re,fourierChar_negative_re,Complex.ofReal_re]
    rw [show 2*Real.pi*(-ell/2)*v = -(Real.pi*ell*v) by ring,
      show 2*Real.pi*(ell/2)*v = Real.pi*ell*v by ring,Real.cos_neg]
    ring
  · simp only [Complex.div_ofNat_im,Complex.add_im,fourierChar_negative_im,Complex.ofReal_im]
    rw [show 2*Real.pi*(-ell/2)*v = -(Real.pi*ell*v) by ring,
      show 2*Real.pi*(ell/2)*v = Real.pi*ell*v by ring,Real.sin_neg]
    ring

/-- The actual constructed majorant's Fourier transform is the explicit
continuous real spectrum, not a newly assumed surrogate. -/
theorem centeredMajorant_fourier {ell : ℝ} (hell : 0 ≤ ell) (v : ℝ) :
    𝓕 (fun x : ℝ => (intervalMajorant (-ell/2) (ell/2) x : ℂ)) v =
      (centeredSpectrum ell v : ℂ) := by
  rw [intervalMajorant_fourier (by linarith : -ell/2 ≤ ell/2)]
  simp only [Circle.smul_def,smul_eq_mul]
  rw [integral_mul_const,centered_fourierChar_integral hell]
  have hp := centered_phase_sum ell v
  have he : (1/2 : ℂ)*((Real.fourierChar (-((-ell/2)*v)) : ℂ)*triangleSpectrum v+
      (Real.fourierChar (-((ell/2)*v)) : ℂ)*triangleSpectrum v) =
      (Real.cos (Real.pi*ell*v) : ℂ)*triangleSpectrum v := by
    rw [← hp]
    ring
  rw [he]
  simp only [centeredSpectrum,bandSpectrum,triangleSpectrum,Complex.ofReal_add,Complex.ofReal_mul]

end TwinBrunSieve.Certificate54
