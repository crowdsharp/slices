import Pass48FourierKernel
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace TwinBrunSieve.Certificate48
open Set MeasureTheory Filter Topology ComplexConjugate
open scoped FourierTransform

theorem spatialKernel_conj (x : ℝ) : conj (spatialKernel x) = spatialKernel x := by
  have h : conj (𝓕⁻ bandSpectrum x) = 𝓕 bandSpectrum x := by
    rw [Real.fourierIntegralInv_eq',Real.fourierIntegral_eq',← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with v
    simp [smul_eq_mul,← Complex.exp_conj,bandSpectrum,mul_neg,neg_mul,map_ofNat]
  exact h.trans (congrFun spatialKernel_eq_fourier x).symm

theorem spatialKernel_im (x : ℝ) : (spatialKernel x).im = 0 := by
  have h := congrArg Complex.im (spatialKernel_conj x)
  simp only [Complex.conj_im] at h
  linarith

/-- A real-valued representative of the actual inverse Fourier kernel. -/
noncomputable def realKernel (x : ℝ) : ℝ := (spatialKernel x).re

theorem spatialKernel_eq_ofReal (x : ℝ) : spatialKernel x = (realKernel x : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [spatialKernel_im]

theorem realKernel_continuous : Continuous realKernel :=
  Complex.continuous_re.comp spatialKernel_continuous

theorem realKernel_even (x : ℝ) : realKernel (-x) = realKernel x := by
  simp only [realKernel,spatialKernel_even]

theorem realKernel_abs_le_one (x : ℝ) : |realKernel x| ≤ 1 := by
  have h := spatialKernel_norm_le_one x
  rwa [spatialKernel_eq_ofReal,Complex.norm_real,Real.norm_eq_abs] at h

/-- The full-line cosine integral is the real part of the Fourier construction. -/
theorem realKernel_eq_cosine_integral (x : ℝ) :
    realKernel x = ∫ v : ℝ, bandProfile v*Real.cos (2*Real.pi*x*v) := by
  have hi := (Real.fourierIntegral_convergent_iff (f := bandSpectrum) x).mpr bandSpectrum_integrable
  change (spatialKernel x).re = _
  rw [spatialKernel_eq_fourier,Real.fourierIntegral_eq]
  change RCLike.re (∫ v : ℝ, Real.fourierChar (-inner v x) • bandSpectrum v) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards [] with v
  simp [Circle.smul_def,Real.fourierChar_apply,bandSpectrum,Complex.exp_re,
    mul_comm,mul_left_comm,mul_assoc]

end TwinBrunSieve.Certificate48
