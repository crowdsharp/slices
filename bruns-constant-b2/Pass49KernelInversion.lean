import Pass49KernelDecay
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace TwinBrunSieve.Certificate49
open Set MeasureTheory Filter Topology
open scoped FourierTransform
open Certificate48

/-- Absolute integrability follows from the proved quadratic envelope. -/
theorem realKernel_integrable : Integrable realKernel := by
  have hi := integrable_inv_one_add_sq.const_mul (1+decayConstant)
  apply hi.mono' realKernel_continuous.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs,div_eq_mul_inv] using realKernel_envelope x

theorem spatialKernel_integrable : Integrable spatialKernel := by
  have h : spatialKernel = fun x => (realKernel x : ℂ) := funext spatialKernel_eq_ofReal
  rw [h]
  exact realKernel_integrable.ofReal

/-- The constructed kernel has exactly the intended frequency profile. -/
theorem fourier_spatialKernel : 𝓕 spatialKernel = bandSpectrum := by
  have hi : Integrable (𝓕 bandSpectrum) := by
    rw [← spatialKernel_eq_fourier]
    exact spatialKernel_integrable
  exact bandSpectrum_continuous.fourier_inversion_inv bandSpectrum_integrable hi

theorem spatialKernel_integral : (∫ x : ℝ, spatialKernel x) = 1 := by
  have h := congrFun fourier_spatialKernel 0
  rw [Real.fourierIntegral_eq] at h
  simpa [bandSpectrum_zero] using h

theorem realKernel_integral : (∫ x : ℝ, realKernel x) = 1 := by
  have h := spatialKernel_integral
  simp_rw [spatialKernel_eq_ofReal] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem realKernel_half_integral : (∫ x in Ioi (0 : ℝ), realKernel x) = 1/2 := by
  have he := integral_comp_neg_Ioi (0 : ℝ) realKernel
  simp only [realKernel_even,neg_zero] at he
  have hs := intervalIntegral.integral_Iic_add_Ioi
    (b := (0 : ℝ)) realKernel_integrable.integrableOn realKernel_integrable.integrableOn
  rw [realKernel_integral,← he] at hs
  linarith

/-- The primitive has the correct positive sign limit, derived from kernel mass. -/
theorem signPrimitive_tendsto_atTop : Tendsto signPrimitive atTop (𝓝 1) := by
  have h := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    realKernel_integrable.integrableOn tendsto_id).const_mul 2
  simpa [signPrimitive,realKernel_half_integral] using h

end TwinBrunSieve.Certificate49
