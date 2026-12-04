import TwinBrunSieve.RealLineParseval
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact translation and positive-dilation laws for the real Fourier transform.
These identities use the actual Fourier integral and retain the endpoint of
its frequency support. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped FourierTransform

/-- Moving a function to the right produces the negative Fourier phase. -/
theorem realFourier_translate (f : ℝ → ℂ) (t ξ : ℝ) :
    𝓕 (fun x => f (x-t)) ξ = Real.fourierChar (-(t*ξ)) • 𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) f (-t)) ξ
  simpa [Real.fourierIntegral, Function.comp_def, sub_eq_add_neg,
    innerₗ_apply, real_inner_comm, mul_comm] using h

/-- Positive dilation changes the Fourier frequency and its Jacobian exactly. -/
theorem realFourier_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x => f (a*x)) ξ = a⁻¹ • 𝓕 f (ξ/a) := by
  rw [Real.fourierIntegral_real_eq, Real.fourierIntegral_real_eq]
  have he : (fun x : ℝ => Real.fourierChar (-(x*ξ)) • f (a*x)) =
      (fun x : ℝ => Real.fourierChar (-((a*x)*(ξ/a))) • f (a*x)) := by
    funext x
    congr 2
    field_simp
    ring
  rw [he, Measure.integral_comp_mul_left (fun v : ℝ => Real.fourierChar (-(v*(ξ/a))) • f v) a]
  rw [abs_of_pos (inv_pos.mpr ha)]

/-- Combined affine transformation, with the phase and positive Jacobian. -/
theorem realFourier_affine (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t ξ : ℝ) :
    𝓕 (fun x => f (a*(x-t))) ξ =
      Real.fourierChar (-(t*ξ)) • (a⁻¹ • 𝓕 f (ξ/a)) := by
  rw [realFourier_translate (fun x => f (a*x)) t ξ, realFourier_dilate f ha]

/-- Positive affine pullback preserves continuity. -/
theorem continuous_affine_pullback {f : ℝ → ℂ} (hf : Continuous f) (a t : ℝ) :
    Continuous (fun x => f (a*(x-t))) :=
  hf.comp (continuous_const.mul (continuous_id.sub continuous_const))

/-- Nonzero affine pullback preserves real-line integrability. -/
theorem integrable_affine_pullback {f : ℝ → ℂ} (hf : Integrable f)
    {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    Integrable (fun x => f (a*(x-t))) :=
  (hf.comp_mul_left' ha).comp_sub_right t

/-- The spatial squared energy changes only by the inverse positive scale. -/
theorem spatial_energy_affine (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ x : ℝ, ‖f (a*(x-t))‖^2) = a⁻¹*(∫ x : ℝ, ‖f x‖^2) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => ‖f (a*x)‖^2) t]
  rw [Measure.integral_comp_mul_left (fun x : ℝ => ‖f x‖^2) a]
  simp only [abs_of_pos (inv_pos.mpr ha), smul_eq_mul]

/-- Affine pullback scales closed-endpoint frequency vanishing exactly. -/
theorem bandlimited_affine {f : ℝ → ℂ} {δ a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ, δ ≤ |ξ| → 𝓕 f ξ = 0) (t : ℝ) :
    ∀ ξ, a*δ ≤ |ξ| → 𝓕 (fun x => f (a*(x-t))) ξ = 0 := by
  intro ξ hξ
  rw [realFourier_affine f ha, hs]
  · simp
  · rw [abs_div, abs_of_pos ha]
    apply (le_div_iff₀ ha).mpr
    nlinarith

end TwinBrunSieve
