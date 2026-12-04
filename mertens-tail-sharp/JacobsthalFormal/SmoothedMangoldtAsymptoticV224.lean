import JacobsthalFormal.SmoothedMangoldtDecayV224

/-! Decay of the explicit numerical error and the resulting limit for the
actual finite smoothed Mangoldt sum. Unsmoothing is a separate next step. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

private theorem sqrt_tendsto_top : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^2)] with x hx
  exact (le_abs_self b).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hx)

/-- The explicit exponential-square-root error tends to zero. -/
theorem smoothedMangoldtDecayBound_tendsto_zero :
    Tendsto smoothedMangoldtDecayBound atTop (𝓝 0) := by
  let k : ℝ := 4000*zetaContourLinearConstant
  have hk : 0 < k := by have := zetaContourLinearConstant_ge_one; dsimp [k]; positivity
  have hu : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    sqrt_tendsto_top.comp Real.tendsto_log_atTop
  have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (hu.atTop_div_const hk)
  have h := hp.const_mul (smoothedMangoldtDecayCoefficient*k^4)
  have hzero : Tendsto (fun x : ℝ => (smoothedMangoldtDecayCoefficient*k^4)*
      ((Real.sqrt (Real.log x)/k)^4*Real.exp (-(Real.sqrt (Real.log x)/k)))) atTop (𝓝 0) := by
    simpa using h
  apply hzero.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hs := Real.sq_sqrt (Real.log_nonneg hx)
  have h4 : (Real.sqrt (Real.log x))^4 = (Real.log x)^2 := by nlinarith
  have he : k^4*(Real.sqrt (Real.log x)/k)^4 = (Real.log x)^2 := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hk)), h4]
  change (smoothedMangoldtDecayCoefficient*k^4)*
    ((Real.sqrt (Real.log x)/k)^4*Real.exp (-(Real.sqrt (Real.log x)/k))) = _
  unfold smoothedMangoldtDecayBound
  change _ = smoothedMangoldtDecayCoefficient*(Real.log x)^2*Real.exp (-Real.sqrt (Real.log x)/k)
  rw [neg_div]
  calc
    _ = smoothedMangoldtDecayCoefficient*(k^4*(Real.sqrt (Real.log x)/k)^4)*
        Real.exp (-(Real.sqrt (Real.log x)/k)) := by ring
    _ = _ := by rw [he]

/-- The actual smoothed Mangoldt sum has main term x/2. -/
theorem smoothedMangoldtSum_div_tendsto_half :
    Tendsto (fun x : ℝ => smoothedMangoldtSum x/x) atTop (𝓝 (1/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
    smoothedMangoldtDecayBound_tendsto_zero
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  exact smoothedMangoldtSum_decay_bound hx

end
end JacobsthalFormal
