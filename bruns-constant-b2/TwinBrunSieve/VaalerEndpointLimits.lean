import TwinBrunSieve.VaalerProfileMonotonicity
import TwinBrunSieve.VaalerEnergyFolding
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Endpoint limits for the explicit interior profile and its energy integrands.
The singular-looking derivative ratio has a finite right limit at zero. -/
namespace TwinBrunSieve
open Set Filter Topology

noncomputable def vaalerSlopeNumerator (v : ℝ) : ℝ :=
  (Real.sin (Real.pi*v))^2+
    Real.pi*(1-2*v)*Real.sin (Real.pi*v)*Real.cos (Real.pi*v)-Real.pi^2*v*(1-v)

/-- The numerator's derivative has a regular, factored form. -/
theorem vaalerSlopeNumerator_hasDerivAt (v : ℝ) :
    HasDerivAt vaalerSlopeNumerator
      (-2*Real.pi^2*(1-2*v)*(Real.sin (Real.pi*v))^2) v := by
  have hi := hasDerivAt_id v
  have hp := hi.const_mul Real.pi
  have h := ((hp.sin.pow 2).add
    (((((hi.const_mul 2).const_sub 1).const_mul Real.pi).mul hp.sin).mul hp.cos)).sub
      (((hi.const_mul (Real.pi^2)).mul (hi.const_sub 1)))
  convert h using 1
  dsimp only [id_eq]
  linear_combination -Real.pi^2*(1-2*v)*(Real.sin_sq_add_cos_sq (Real.pi*v))

theorem vaalerJhatSlope_eq_numerator {v : ℝ} (hv : v ∈ Ioo 0 1) :
    vaalerJhatSlope v = vaalerSlopeNumerator v/(Real.sin (Real.pi*v))^2 := by
  have hn := ne_of_gt (vaaler_sin_pos hv)
  unfold vaalerJhatSlope vaalerSlopeNumerator
  field_simp
  ring

/-- The elementary scaled sine quotient at the endpoint. -/
theorem vaaler_sin_div_tendsto_zero :
    Tendsto (fun v : ℝ => Real.sin (Real.pi*v)/v) (𝓝[>] 0) (𝓝 Real.pi) := by
  have hd : HasDerivAt (fun v : ℝ => Real.sin (Real.pi*v)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sin
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right

theorem vaalerJhatCore_tendsto_zero :
    Tendsto vaalerJhatCore (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun v : ℝ => Real.cos (Real.pi*v)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto (Real.pi*0)).comp (ht.const_mul Real.pi)
  have h := ((((ht.const_sub 1).const_mul Real.pi).mul hc).div
    vaaler_sin_div_tendsto_zero Real.pi_ne_zero).add ht
  convert h using 1
  · funext v
    dsimp [vaalerJhatCore]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · simp [Real.pi_ne_zero]

/-- One application of the zero-over-zero rule resolves the cubic numerator. -/
theorem vaalerSlopeNumerator_div_cube_tendsto_zero :
    Tendsto (fun v : ℝ => vaalerSlopeNumerator v/v^3) (𝓝[>] 0)
      (𝓝 (-2*Real.pi^4/3)) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun v : ℝ =>
      (-2*Real.pi^2*(1-2*v)*(Real.sin (Real.pi*v))^2)/(3*v^2))
      (𝓝[>] 0) (𝓝 (-2*Real.pi^4/3)) := by
    have h := (((ht.const_mul 2).const_sub 1).const_mul (-2*Real.pi^2/3)).mul
      (vaaler_sin_div_tendsto_zero.pow 2)
    have hh : Tendsto (fun v : ℝ => (-2*Real.pi^2/3)*(1-2*v)*
        (Real.sin (Real.pi*v)/v)^2) (𝓝[>] 0) (𝓝 (-2*Real.pi^4/3)) := by
      convert h using 1
      ring
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hn : v ≠ 0 := ne_of_gt hv
    field_simp
  have hg : ∀ v : ℝ, HasDerivAt (fun x : ℝ => x^3) (3*v^2) v := by
    intro v
    convert (hasDerivAt_id v).pow 3 using 1
    norm_num
  have hg' : ∀ᶠ v : ℝ in 𝓝[>] 0, 3*v^2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hn : v ≠ 0 := ne_of_gt hv
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)
  have hf0 : Tendsto vaalerSlopeNumerator (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto vaalerSlopeNumerator (𝓝[>] 0) (𝓝 (vaalerSlopeNumerator 0)) :=
      (vaalerSlopeNumerator_hasDerivAt 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [vaalerSlopeNumerator] using h
  have hg0 : Tendsto (fun v : ℝ => v^3) (𝓝[>] 0) (𝓝 0) := by simpa using ht.pow 3
  exact HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall vaalerSlopeNumerator_hasDerivAt)
    (Eventually.of_forall hg) hg' hf0 hg0 hdiv

/-- The exact finite endpoint value of the derivative ratio. -/
theorem vaalerJhatSlope_div_tendsto_zero :
    Tendsto (fun v : ℝ => vaalerJhatSlope v/v) (𝓝[>] 0)
      (𝓝 (-2*Real.pi^2/3)) := by
  have h := vaalerSlopeNumerator_div_cube_tendsto_zero.div
    (vaaler_sin_div_tendsto_zero.pow 2) (pow_ne_zero 2 Real.pi_ne_zero)
  have hh : Tendsto (fun v : ℝ => (vaalerSlopeNumerator v/v^3)/
      (Real.sin (Real.pi*v)/v)^2) (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
    convert h using 1
    field_simp
    ring
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with v hv hv1
  rw [vaalerJhatSlope_eq_numerator ⟨hv,hv1⟩]
  have hn := ne_of_gt (vaaler_sin_pos ⟨hv,hv1⟩)
  have hv0 : v ≠ 0 := ne_of_gt hv
  field_simp
  ring

/-- Reflection exchanges the left endpoint at one with the right endpoint at zero. -/
theorem vaaler_reflect_tendsto_one_left :
    Tendsto (fun v : ℝ => 1-v) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto (fun v : ℝ => v) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.const_sub 1
  · filter_upwards [self_mem_nhdsWithin] with v hv
    change 0 < 1-v
    exact sub_pos.mpr hv

theorem vaalerJhatCore_tendsto_one : Tendsto vaalerJhatCore (𝓝[<] 1) (𝓝 0) := by
  have h := (vaalerJhatCore_tendsto_zero.comp vaaler_reflect_tendsto_one_left).const_sub 1
  simpa only [Function.comp_def, vaalerJhatCore_reflect, sub_sub_cancel, sub_self] using h

theorem vaalerJhatSlope_tendsto_zero : Tendsto vaalerJhatSlope (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun v : ℝ => (vaalerJhatSlope v/v)*v) (𝓝[>] 0) (𝓝 0) := by
    simpa using vaalerJhatSlope_div_tendsto_zero.mul ht
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact div_mul_cancel₀ _ (ne_of_gt hv)

theorem vaalerJhatSlope_tendsto_one : Tendsto vaalerJhatSlope (𝓝[<] 1) (𝓝 0) := by
  simpa only [Function.comp_def, vaalerJhatSlope_reflect] using
    vaalerJhatSlope_tendsto_zero.comp vaaler_reflect_tendsto_one_left

/-- Endpoint ratio limit with Lean's actual derivative operator. -/
theorem vaalerJhatCore_deriv_div_tendsto_zero :
    Tendsto (fun v : ℝ => deriv vaalerJhatCore v/v) (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
  apply vaalerJhatSlope_div_tendsto_zero.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with v hv hv1
  rw [vaalerJhatCore_deriv ⟨hv,hv1⟩]

theorem vaalerEnergyIntegrand_tendsto_zero :
    Tendsto vaalerEnergyIntegrand (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
  have h := vaalerJhatSlope_div_tendsto_zero.mul vaalerJhatCore_tendsto_zero
  convert h using 1
  · funext v
    dsimp [vaalerEnergyIntegrand]
    ring
  · simp

theorem vaalerEnergyIntegrand_tendsto_one :
    Tendsto vaalerEnergyIntegrand (𝓝[<] 1) (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [vaalerEnergyIntegrand] using
    (vaalerJhatSlope_tendsto_one.mul vaalerJhatCore_tendsto_one).div ht one_ne_zero

theorem vaalerFoldedIntegrand_tendsto_zero :
    Tendsto vaalerFoldedIntegrand (𝓝[>] 0) (𝓝 (-2*Real.pi^2/3)) := by
  have ht : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun v : ℝ => 1-v) (𝓝[>] 0) (𝓝 1) := by simpa using ht.const_sub 1
  have htail : Tendsto (fun v : ℝ => vaalerJhatSlope v*(1-vaalerJhatCore v)/(1-v))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (vaalerJhatSlope_tendsto_zero.mul
      (vaalerJhatCore_tendsto_zero.const_sub 1)).div hden one_ne_zero
  have h := vaalerEnergyIntegrand_tendsto_zero.add htail
  simpa only [add_zero, ← vaalerEnergyIntegrand_reflect, ← vaalerFoldedIntegrand_eq] using h

theorem vaalerFoldedIntegrand_tendsto_one :
    Tendsto vaalerFoldedIntegrand (𝓝[<] 1) (𝓝 (-2*Real.pi^2/3)) := by
  simpa only [Function.comp_def, vaalerFoldedIntegrand_reflect] using
    vaalerFoldedIntegrand_tendsto_zero.comp vaaler_reflect_tendsto_one_left

end TwinBrunSieve
