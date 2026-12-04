import TwinBrunSieve.CompactTorusLift
import Mathlib.Analysis.Fourier.Inversion

/-! Fourier inversion for the actual compactly supported transform, followed
by the constructed torus lift. No integer-sample identity is assumed. -/
namespace TwinBrunSieve
open MeasureTheory Set
open scoped FourierTransform
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem compactFrequency_hasCompactSupport {δ : ℝ} {h : ℝ → ℂ}
    (hs : ∀ x, δ ≤ |x| → h x = 0) : HasCompactSupport h := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-δ) δ) isCompact_Icc
  intro x hx
  have hlt : |x| < δ := by
    by_contra hn
    exact hx (hs x (le_of_not_gt hn))
  exact ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩

theorem compactFrequency_integrable {δ : ℝ} {h : ℝ → ℂ}
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0) : Integrable h :=
  hc.integrable_of_hasCompactSupport (compactFrequency_hasCompactSupport hs)

theorem realFourier_continuous {F : ℝ → ℂ} (hF : Integrable F) : Continuous (𝓕 F) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by
      change Continuous (fun p : ℝ × ℝ => inner (𝕜 := ℝ) p.1 p.2)
      exact continuous_fst.inner continuous_snd) hF

/-- The positive-exponential convention matches the inverse Fourier transform. -/
theorem compactTorusKernel_sample_inverse {δ : ℝ} (hδ : δ ≤ 1/2) (h : ℝ → ℂ)
    (hc : Continuous h) (hs : ∀ x, δ ≤ |x| → h x = 0) (n : ℤ) :
    torusKernelSample (compactTorusKernel hδ h hc hs) n = 𝓕⁻ h (n : ℝ) := by
  rw [compactTorusKernel_sample,Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [fourier_coe_apply]
  simp only [div_one,smul_eq_mul,RCLike.inner_apply,conj_trivial]
  congr 2
  push_cast
  ring

noncomputable def bandlimitedTorusKernel {δ : ℝ} (hδ : δ ≤ 1/2)
    (F : ℝ → ℂ) (hF : Integrable F) (hs : ∀ x, δ ≤ |x| → 𝓕 F x = 0) :
    C(AddCircle (1 : ℝ), ℂ) :=
  compactTorusKernel hδ (𝓕 F) (realFourier_continuous hF) hs

theorem bandlimitedTorusKernel_supported {δ : ℝ} (hδ : δ ≤ 1/2)
    (F : ℝ → ℂ) (hF : Integrable F) (hs : ∀ x, δ ≤ |x| → 𝓕 F x = 0)
    (a : AddCircle (1 : ℝ)) (ha : a ∉ Metric.ball 0 δ) :
    bandlimitedTorusKernel hδ F hF hs a = 0 :=
  compactTorusKernel_supported hδ (𝓕 F) (realFourier_continuous hF) hs a ha

theorem bandlimitedTorusKernel_energy {δ : ℝ} (hδ : δ ≤ 1/2)
    (F : ℝ → ℂ) (hF : Integrable F) (hs : ∀ x, δ ≤ |x| → 𝓕 F x = 0) :
    (∫ a, ‖bandlimitedTorusKernel hδ F hF hs a‖^2 ∂AddCircle.haarAddCircle) =
      ∫ x : ℝ, ‖𝓕 F x‖^2 :=
  compactTorusKernel_energy hδ (𝓕 F) (realFourier_continuous hF) hs

/-- Actual Fourier inversion, including every integer and interval endpoint. -/
theorem bandlimitedTorusKernel_sample {δ : ℝ} (hδ : δ ≤ 1/2)
    (F : ℝ → ℂ) (hF : Integrable F) (hc : Continuous F)
    (hs : ∀ x, δ ≤ |x| → 𝓕 F x = 0) (n : ℤ) :
    torusKernelSample (bandlimitedTorusKernel hδ F hF hs) n = F (n : ℝ) := by
  rw [bandlimitedTorusKernel,compactTorusKernel_sample_inverse]
  exact hF.fourier_inversion (compactFrequency_integrable (realFourier_continuous hF) hs)
    hc.continuousAt

theorem bandlimitedTorusKernel_majorizes {δ : ℝ} (hδ : δ ≤ 1/2)
    (F : ℝ → ℂ) (hF : Integrable F) (hc : Continuous F)
    (hs : ∀ x, δ ≤ |x| → 𝓕 F x = 0) {n : ℤ} (hn : 1 ≤ (F (n : ℝ)).re) :
    1 ≤ (torusKernelSample (bandlimitedTorusKernel hδ F hF hs) n).re := by
  rw [bandlimitedTorusKernel_sample hδ F hF hc hs]
  exact hn

end TwinBrunSieve
