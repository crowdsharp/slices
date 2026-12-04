import Pass51SincTransform

namespace TwinBrunSieve.Certificate51
open Set MeasureTheory Filter Topology
open scoped FourierTransform
open Certificate48 Certificate49 Certificate50

/-- The primitive part is an integral of translates of the actual kernel. -/
theorem signPrimitive_interval (a b x : ℝ) :
    (signPrimitive (x-a)+signPrimitive (b-x))/2 =
      ∫ t in a..b, realKernel (x-t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x-b) (b := x-a) (fun t _ => signPrimitive_hasDerivAt t)
    ((continuous_const.mul realKernel_continuous).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have ho : signPrimitive (b-x) = -signPrimitive (x-b) := by
    rw [show b-x = -(x-b) by ring,signPrimitive_odd]
  rw [intervalIntegral.integral_comp_sub_left,ho]
  linarith

noncomputable def intervalKernel (a b x : ℝ) : ℂ :=
  ∫ t in Ioc a b, spatialKernel (x-t)

theorem intervalKernel_eq {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalKernel a b x = (((signPrimitive (x-a)+signPrimitive (b-x))/2 : ℝ) : ℂ) := by
  simp_rw [intervalKernel,spatialKernel_eq_ofReal]
  rw [integral_complex_ofReal,signPrimitive_interval a b x,intervalIntegral.integral_of_le hab]

theorem intervalKernel_integrand_integrable (a b v : ℝ) :
    Integrable (fun p : ℝ × ℝ => Real.fourierChar (-(p.1*v)) • spatialKernel (p.1-p.2))
      (volume.prod (volume.restrict (Ioc a b))) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      Real.fourierChar (-(p.1*v)) • spatialKernel (p.1-p.2)) :=
    (Real.continuous_fourierChar.comp ((continuous_fst.mul continuous_const).neg)).smul
      (spatialKernel_continuous.comp (continuous_fst.sub continuous_snd))
  apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [] with t
    have h := (Real.fourierIntegral_convergent_iff (f := fun x => spatialKernel (x-t)) v).mpr
      (spatialKernel_integrable.comp_sub_right t)
    simpa [mul_comm] using h
  · simp only [Circle.norm_smul]
    have he (y : ℝ) : (∫ x : ℝ, ‖spatialKernel (x-y)‖) = ∫ x : ℝ, ‖spatialKernel x‖ :=
      integral_sub_right_eq_self (fun x : ℝ => ‖spatialKernel x‖) y
    simp_rw [he]
    exact integrable_const _

theorem intervalKernel_integrable (a b : ℝ) : Integrable (intervalKernel a b) := by
  have h := (intervalKernel_integrand_integrable a b 0).integral_prod_left
  simpa [intervalKernel] using h

theorem fourier_translate (f : ℝ → ℂ) (t v : ℝ) :
    𝓕 (fun x => f (x-t)) v = Real.fourierChar (-(t*v)) • 𝓕 f v := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) f (-t)) v
  simpa [Real.fourierIntegral,Function.comp_def,sub_eq_add_neg,
    innerₗ_apply,real_inner_comm,mul_comm] using h

theorem intervalKernel_fourier (a b v : ℝ) :
    𝓕 (intervalKernel a b) v =
      ∫ t in Ioc a b, Real.fourierChar (-(t*v)) • bandSpectrum v := by
  rw [Real.fourierIntegral_real_eq]
  simp_rw [intervalKernel,Circle.smul_def,← integral_smul]
  change (∫ x : ℝ, ∫ t in Ioc a b, Real.fourierChar (-(x*v)) • spatialKernel (x-t)) = _
  rw [integral_integral_swap (intervalKernel_integrand_integrable a b v)]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← Real.fourierIntegral_real_eq,fourier_translate,fourier_spatialKernel]
  rfl

end TwinBrunSieve.Certificate51
