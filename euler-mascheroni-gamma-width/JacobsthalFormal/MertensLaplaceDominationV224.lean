import JacobsthalFormal.MertensLaplaceIdentityV224

/-! Uniform integrable control for the Abelian comparison. The large constant
below is only an analytic majorant: no finite certificate range is enlarged. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

theorem mertensPrimeHarmonicBelow_nonneg (u : ℝ) : 0 ≤ mertensPrimeHarmonicBelow u := by
  unfold mertensPrimeHarmonicBelow mertensPrimeHarmonicPrefix
  apply Finset.sum_nonneg
  intro p _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

theorem mertensPrimeHarmonicBelow_monotone : Monotone mertensPrimeHarmonicBelow := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.ceil_le_ceil hab))
  intro p _ _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

def mertensLaplaceError (ε x : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow (Real.exp (x/ε))-Real.log (x/ε)-mertensHarmonicLimit

def mertensLaplaceMajorantConstant : ℝ :=
  mertensPrimeHarmonicBelow (Real.exp 36288)+|mertensHarmonicLimit|+|Real.log 36288|+2

/-- A single logarithmic majorant works for every 0<epsilon<=1 and x>0. -/
theorem mertensLaplaceError_bound {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 0 < x) :
    |mertensLaplaceError ε x| ≤ mertensLaplaceMajorantConstant+|Real.log x| := by
  have hy : 0 < x/ε := div_pos hx hε
  have hM := mertensPrimeHarmonicBelow_nonneg (Real.exp 36288)
  have hC := abs_nonneg mertensHarmonicLimit
  have hL := abs_nonneg (Real.log (36288:ℝ))
  have hX := abs_nonneg (Real.log x)
  by_cases ht : 36288 ≤ x/ε
  · have hu : 36288 < Real.exp (x/ε) := by
      have h := Real.add_one_le_exp (x/ε)
      linarith
    have h := mertensHarmonicLimit_error_below hu
    dsimp [supportPrimeErrorBelow] at h
    simp only [Real.log_exp] at h
    have hb : (151/100:ℝ)/(x/ε) ≤ 2 := (div_le_iff₀ hy).mpr (by linarith)
    have he : mertensLaplaceError ε x =
        mertensPrimeHarmonicBelow (Real.exp (x/ε))-(Real.log (x/ε)+mertensHarmonicLimit) := by
      unfold mertensLaplaceError
      ring
    rw [he]
    exact (h.trans hb).trans (by dsimp [mertensLaplaceMajorantConstant]; linarith)
  · have hA := mertensPrimeHarmonicBelow_monotone (Real.exp_le_exp.mpr (le_of_not_ge ht))
    have hA0 := mertensPrimeHarmonicBelow_nonneg (Real.exp (x/ε))
    have hxy : x ≤ x/ε := (le_div_iff₀ hε).mpr (by nlinarith)
    have hlogL := Real.log_le_log hx hxy
    have hlogU := Real.log_le_log hy (le_of_not_ge ht)
    have hcL := neg_abs_le mertensHarmonicLimit
    have hcU := le_abs_self mertensHarmonicLimit
    have hxL := neg_abs_le (Real.log x)
    have hlU := le_abs_self (Real.log (36288:ℝ))
    apply abs_le.mpr
    dsimp [mertensLaplaceError, mertensLaplaceMajorantConstant]
    constructor <;> linarith

theorem mertensLaplaceError_measurable (ε : ℝ) : Measurable (mertensLaplaceError ε) := by
  have hd : Measurable (fun x : ℝ => x/ε) := measurable_id.div_const ε
  exact ((mertensPrimeHarmonicBelow_measurable.comp (Real.measurable_exp.comp hd)).sub
    (Real.measurable_log.comp hd)).sub measurable_const

theorem mertensLaplaceError_integrable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun x : ℝ => mertensLaplaceError ε x*Real.exp (-x)) (Ioi 0) := by
  apply (mertens_laplace_majorant_integrable mertensLaplaceMajorantConstant).mono'
    ((mertensLaplaceError_measurable ε).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ‖mertensLaplaceError ε x*Real.exp (-x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (mertensLaplaceError_bound hε hε1 hx) (Real.exp_pos _).le

/-- For each positive x, the sampled harmonic error vanishes at epsilon=0+. -/
theorem mertensLaplaceError_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => mertensLaplaceError ε x) (𝓝[>] 0) (𝓝 0) := by
  have hy : Tendsto (fun ε : ℝ => x/ε) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hx
  have hu := Real.tendsto_exp_atTop.comp hy
  have h := (mertensCenteredHarmonicBelow_tendsto.comp hu).sub_const mertensHarmonicLimit
  simpa only [Function.comp_def, mertensLaplaceError, Real.log_exp, sub_self] using h

/-- Dominated convergence justifies the Abelian error limit. -/
theorem mertensLaplaceError_integral_tendsto :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in Ioi 0, mertensLaplaceError ε x*Real.exp (-x))
      (𝓝[>] 0) (𝓝 0) := by
  have hmeas : ∀ ε : ℝ, AEStronglyMeasurable
      (fun x => mertensLaplaceError ε x*Real.exp (-x)) (volume.restrict (Ioi 0)) := by
    intro ε
    exact ((mertensLaplaceError_measurable ε).mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖mertensLaplaceError ε x*Real.exp (-x)‖ ≤
        (mertensLaplaceMajorantConstant+|Real.log x|)*Real.exp (-x) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε hε hε1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mertensLaplaceError_bound hε (le_of_lt hε1) hx)
      (Real.exp_pos _).le
  have hlim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun ε : ℝ => mertensLaplaceError ε x*Real.exp (-x)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [zero_mul] using (mertensLaplaceError_tendsto hx).mul_const (Real.exp (-x))
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => (mertensLaplaceMajorantConstant+|Real.log x|)*Real.exp (-x))
    (Eventually.of_forall hmeas) hbound
    (mertens_laplace_majorant_integrable mertensLaplaceMajorantConstant) hlim

end
end JacobsthalFormal
