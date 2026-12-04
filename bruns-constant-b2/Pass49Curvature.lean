import Pass48Primitive
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace TwinBrunSieve.Certificate49
open Set Filter Topology MeasureTheory
open Certificate48

/-- The interior second derivative, arranged to expose its finite endpoint limits. -/
noncomputable def profileCurvature (v : ℝ) : ℝ :=
  -2*Real.pi^2*(1-2*v) -
    2*Real.pi*(Real.cos (Real.pi*v)/Real.sin (Real.pi*v))*vaalerJhatSlope v

theorem profile_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt vaalerJhatContinuous (vaalerJhatSlope v) v := by
  apply (vaalerJhatCore_hasDerivAt hv).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
  exact vaalerJhatContinuous_eq hu

theorem slope_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt vaalerJhatSlope (profileCurvature v) v := by
  have hn := ne_of_gt (vaaler_sin_pos hv)
  have hd := (vaalerSlopeNumerator_hasDerivAt v).div
    (((hasDerivAt_id v).const_mul Real.pi).sin.pow 2) (pow_ne_zero 2 hn)
  have he : vaalerJhatSlope =ᶠ[𝓝 v]
      (fun u => vaalerSlopeNumerator u/(Real.sin (Real.pi*u))^2) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
    exact vaalerJhatSlope_eq_numerator hu
  convert hd.congr_of_eventuallyEq he using 1
  rw [profileCurvature,vaalerJhatSlope_eq_numerator hv]
  dsimp only [id_eq]
  field_simp
  <;> ring

theorem curvature_continuousOn : ContinuousOn profileCurvature (Ioo 0 1) := by
  intro v hv
  have hn := ne_of_gt (vaaler_sin_pos hv)
  apply ContinuousAt.continuousWithinAt
  unfold profileCurvature vaalerJhatSlope
  fun_prop (disch := simp [hn])

theorem curvature_reflect (v : ℝ) : profileCurvature (1-v) = -profileCurvature v := by
  have h : Real.pi*(1-v) = Real.pi-Real.pi*v := by ring
  simp only [profileCurvature,h,Real.cos_pi_sub,Real.sin_pi_sub,vaalerJhatSlope_reflect]
  ring

theorem curvature_tendsto_zero :
    Tendsto profileCurvature (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun v : ℝ => Real.cos (Real.pi*v)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto (Real.pi*0)).comp (ht.const_mul Real.pi)
  have hq := (hc.mul vaalerJhatSlope_div_tendsto_zero).div
    vaaler_sin_div_tendsto_zero Real.pi_ne_zero
  have h := (((ht.const_mul 2).const_sub 1).const_mul (-2*Real.pi^2)).sub
    (hq.const_mul (2*Real.pi))
  have hh : Tendsto (fun v : ℝ => -2*Real.pi^2*(1-2*v)-
      2*Real.pi*(Real.cos (Real.pi*v)*(vaalerJhatSlope v/v)/(Real.sin (Real.pi*v)/v)))
      (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
    convert h using 1
    field_simp
    <;> ring
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hn : v ≠ 0 := ne_of_gt hv
  dsimp only [profileCurvature]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  <;> ring

theorem curvature_tendsto_one :
    Tendsto profileCurvature (𝓝[<] 1) (𝓝 (2*Real.pi^2/3)) := by
  have h := (curvature_tendsto_zero.comp vaaler_reflect_tendsto_one_left).neg
  simpa only [Function.comp_def,curvature_reflect,neg_neg,neg_div,neg_mul] using h

theorem curvature_intervalIntegrable : IntervalIntegrable profileCurvature volume 0 1 :=
  intervalIntegrable_of_finite_interior_limits zero_lt_one curvature_continuousOn
    curvature_tendsto_zero curvature_tendsto_one

/-- Completion of the first derivative at its two zero endpoint limits. -/
noncomputable def slopeContinuous : ℝ → ℝ := extendFrom (Ioo 0 1) vaalerJhatSlope

theorem slopeContinuous_continuousOn : ContinuousOn slopeContinuous (Icc 0 1) :=
  continuousOn_Icc_extendFrom_Ioo (by norm_num) vaalerJhatSlope_continuousOn
    vaalerJhatSlope_tendsto_zero vaalerJhatSlope_tendsto_one

theorem slopeContinuous_eq {v : ℝ} (hv : v ∈ Ioo 0 1) :
    slopeContinuous v = vaalerJhatSlope v :=
  extendFrom_extends vaalerJhatSlope_continuousOn v hv

theorem slopeContinuous_zero : slopeContinuous 0 = 0 :=
  eq_lim_at_left_extendFrom_Ioo zero_lt_one vaalerJhatSlope_tendsto_zero

theorem slopeContinuous_one : slopeContinuous 1 = 0 :=
  eq_lim_at_right_extendFrom_Ioo zero_lt_one vaalerJhatSlope_tendsto_one

theorem slopeContinuous_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt slopeContinuous (profileCurvature v) v := by
  apply (slope_hasDerivAt hv).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
  exact slopeContinuous_eq hu

theorem slopeContinuous_intervalIntegrable : IntervalIntegrable slopeContinuous volume 0 1 :=
  slopeContinuous_continuousOn.intervalIntegrable_of_Icc zero_le_one

end TwinBrunSieve.Certificate49
