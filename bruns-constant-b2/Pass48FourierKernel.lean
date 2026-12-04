import Pass48BandProfile
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace TwinBrunSieve.Certificate48
open Set MeasureTheory Filter Topology ComplexConjugate
open scoped FourierTransform

/-- The real frequency profile viewed in the complex Fourier-transform space. -/
noncomputable def bandSpectrum (v : ℝ) : ℂ := bandProfile v

theorem bandSpectrum_continuous : Continuous bandSpectrum :=
  Complex.continuous_ofReal.comp bandProfile_continuous

theorem bandSpectrum_integrable : Integrable bandSpectrum := bandProfile_integrable.ofReal

theorem bandSpectrum_even (v : ℝ) : bandSpectrum (-v) = bandSpectrum v := by
  simp only [bandSpectrum,bandProfile_even]

theorem bandSpectrum_zero : bandSpectrum 0 = 1 := by
  simp [bandSpectrum,bandProfile_zero]

theorem bandSpectrum_eq_zero {v : ℝ} (hv : 1 ≤ |v|) : bandSpectrum v = 0 := by
  simp [bandSpectrum,bandProfile_eq_zero hv]

theorem bandSpectrum_integral_norm : (∫ v : ℝ, ‖bandSpectrum v‖) = 1 := by
  have hn (v : ℝ) : ‖bandSpectrum v‖ = bandProfile v := by
    simp [bandSpectrum,abs_of_nonneg (bandProfile_mem_Icc v).1]
  simp only [hn,bandProfile_integral]

/-- The actual inverse-Fourier kernel associated with the Vaaler profile. -/
noncomputable def spatialKernel : ℝ → ℂ := 𝓕⁻ bandSpectrum

/-- Evenness of the frequency profile identifies the two Fourier signs. -/
theorem spatialKernel_eq_fourier : spatialKernel = 𝓕 bandSpectrum := by
  rw [spatialKernel,Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]
  simp only [bandSpectrum_even]

theorem spatialKernel_continuous : Continuous spatialKernel := by
  rw [spatialKernel_eq_fourier]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner bandSpectrum_integrable

theorem spatialKernel_even (x : ℝ) : spatialKernel (-x) = spatialKernel x := by
  change 𝓕⁻ bandSpectrum (-x) = spatialKernel x
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_neg,spatialKernel_eq_fourier]

/-- The exact mass gives a global norm bound, not a numerical approximation. -/
theorem spatialKernel_norm_le_one (x : ℝ) : ‖spatialKernel x‖ ≤ 1 := by
  rw [spatialKernel_eq_fourier,← bandSpectrum_integral_norm]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) bandSpectrum x

end TwinBrunSieve.Certificate48
