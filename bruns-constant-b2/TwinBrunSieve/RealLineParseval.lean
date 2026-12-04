import TwinBrunSieve.BandlimitedKernel

/-! Real-line Parseval for continuous integrable functions with integrable
Fourier transform. Square integrability on both sides is proved, rather than
hidden in a potentially undefined Bochner integral. The compact-frequency
specialization supplies the spatial-energy form needed by the majorant. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped FourierTransform
set_option maxHeartbeats 2000000

theorem realFourier_conjugate (g : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun ξ => starRingEnd ℂ (g ξ)) x = starRingEnd ℂ (𝓕⁻ g x) := by
  rw [Real.fourierIntegral_eq,Real.fourierIntegralInv_eq,← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [Circle.smul_def,smul_eq_mul,map_mul,Circle.starRingEnd_addChar]

theorem integrable_complex_conjugate {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (fun ξ => starRingEnd ℂ (g ξ)) := by
  apply hg.mono (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  filter_upwards [] with ξ
  simp

/-- Hermitian Fourier pairing, obtained from the proved bilinear Fubini rule. -/
theorem realFourier_hermitian_pairing {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ : ℝ, 𝓕 f ξ * starRingEnd ℂ (g ξ)) =
      ∫ x : ℝ, f x * starRingEnd ℂ (𝓕⁻ g x) := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf
    (integrable_complex_conjugate hg)
  simp only [flip_innerₗ,smul_eq_mul] at h
  change (∫ ξ : ℝ, 𝓕 f ξ * starRingEnd ℂ (g ξ)) =
    ∫ x : ℝ, f x * 𝓕 (fun ξ => starRingEnd ℂ (g ξ)) x at h
  simpa only [realFourier_conjugate] using h

/-- Parseval with both L1 premises and pointwise inversion proved upstream.
The two squared norms are integrable by the preceding theorems. -/
theorem realFourier_parseval {f : ℝ → ℂ} (hc : Continuous f)
    (hf : Integrable f) (hft : Integrable (𝓕 f)) :
    (∫ ξ : ℝ, ‖𝓕 f ξ‖^2) = ∫ x : ℝ, ‖f x‖^2 := by
  have h := realFourier_hermitian_pairing hf hft
  rw [hc.fourier_inversion hf hft] at h
  simp_rw [Complex.mul_conj',← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem bandlimited_parseval {δ : ℝ} {f : ℝ → ℂ}
    (hc : Continuous f) (hf : Integrable f)
    (hs : ∀ ξ, δ ≤ |ξ| → 𝓕 f ξ = 0) :
    (∫ ξ : ℝ, ‖𝓕 f ξ‖^2) = ∫ x : ℝ, ‖f x‖^2 :=
  realFourier_parseval hc hf (compactFrequency_integrable (realFourier_continuous hf) hs)

end TwinBrunSieve
