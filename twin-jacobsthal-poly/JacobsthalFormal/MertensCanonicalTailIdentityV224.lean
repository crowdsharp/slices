import JacobsthalFormal.MertensWeightedTailKernelsV224

/-! Exact finite and infinite Abel identities at the canonical Mertens constant.
The infinite integral is absolutely convergent by a proved elementary bound. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Filter Set
open scoped Topology
noncomputable section

/-- The finite identity retains the endpoint errors instead of discarding them. -/
theorem mertensCenteredHarmonic_weighted_identity {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) :
    mertensCenteredHarmonic b-mertensCenteredHarmonic a =
      mertensWeightedRemainder b/Real.log b - mertensWeightedRemainder a/Real.log a +
      ∫ t in a..b, mertensWeightedRemainder t*mertensLogTailKernel t := by
  have hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun x => 1/Real.log x) t :=
    fun t ht => (mertens_inv_log_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ Real.log t :=
    fun t ht => (Real.hasDerivAt_log (by linarith [ht.1])).differentiableAt
  have hdG : ContinuousOn (deriv Real.log) (Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc a b) :=
      continuousOn_const.div continuousOn_id
        (fun t ht => by change t ≠ 0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using
      (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).deriv
  have h := support_abel_error_identity primeLogWeight (G := Real.log)
    (by linarith) hab hf hG (mertens_inv_log_deriv_continuous ha) hdG
  rw [mertens_loglog_integral ha hab] at h
  have hi : (∫ t in a..b, deriv (fun x : ℝ => 1/Real.log x) t *
      (supportCumulative primeLogWeight t-Real.log t)) =
      -(∫ t in a..b, mertensWeightedRemainder t*mertensLogTailKernel t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    dsimp only
    rw [(mertens_inv_log_hasDeriv (ha.trans_le ht.1)).deriv]
    dsimp [mertensWeightedRemainder, mertensLogTailKernel]
    ring
  rw [hi] at h
  rw [mertensCenteredHarmonic_sub hab, h]
  dsimp [mertensWeightedRemainder]
  ring

/-- Canonical prime-harmonic error as an absolutely convergent weighted tail.
There is no unproved distribution or error-bound hypothesis. -/
theorem mertensPrimeError_tail_identity {a : ℝ} (ha : 36288 ≤ a) :
    supportPrimeError mertensPrimeConstant a =
      mertensWeightedRemainder a/Real.log a -
      ∫ t in Ioi a, mertensWeightedRemainder t*mertensLogTailKernel t := by
  have hleft : Tendsto (fun b => mertensCenteredHarmonic b-mertensCenteredHarmonic a)
      atTop (𝓝 (mertensPrimeConstant-mertensCenteredHarmonic a)) :=
    mertensPrimeConstant_harmonic_tendsto.sub_const _
  have hright := (mertensWeightedRemainder_div_log_tendsto.sub_const
    (mertensWeightedRemainder a/Real.log a)).add
    (intervalIntegral_tendsto_integral_Ioi a
      (mertensWeightedRemainder_kernel_integrable ha) tendsto_id)
  have heq : (fun b => mertensCenteredHarmonic b-mertensCenteredHarmonic a) =ᶠ[atTop]
      (fun b => mertensWeightedRemainder b/Real.log b -
        mertensWeightedRemainder a/Real.log a +
          ∫ t in a..b, mertensWeightedRemainder t*mertensLogTailKernel t) := by
    filter_upwards [eventually_ge_atTop a] with b hb
    exact mertensCenteredHarmonic_weighted_identity (by linarith) hb
  have he := tendsto_nhds_unique (hleft.congr' heq) hright
  dsimp [mertensCenteredHarmonic, supportPrimeError] at *
  linarith

/-- A constant shift in the weighted remainder cancels exactly.
This permits subsequent sharp estimates to use their natural centering. -/
theorem mertensPrimeError_shifted_tail_identity {a : ℝ} (ha : 36288 ≤ a) (c : ℝ) :
    supportPrimeError mertensPrimeConstant a =
      (mertensWeightedRemainder a-c)/Real.log a -
      ∫ t in Ioi a, (mertensWeightedRemainder t-c)*mertensLogTailKernel t := by
  have hi := integral_sub (mertensWeightedRemainder_kernel_integrable ha)
    ((mertensLogTailKernel_integrable (show 1 < a by linarith)).const_mul c)
  simp only [Pi.sub_apply] at hi
  simp_rw [sub_mul]
  rw [hi, integral_mul_left, mertensLogTailKernel_integral (by linarith)]
  rw [mertensPrimeError_tail_identity ha]
  ring

/-- Pointwise bounds preserve the actual finite weighted sum at the endpoint. -/
theorem mertensPrimeError_endpoint_bounds {a : ℝ} (ha : 36288 ≤ a) :
    (mertensWeightedRemainder a+337/1000)/Real.log a ≤
      supportPrimeError mertensPrimeConstant a ∧
    supportPrimeError mertensPrimeConstant a ≤
      (mertensWeightedRemainder a+1847/1000)/Real.log a := by
  have hK := mertensLogTailKernel_integrable (show 1 < a by linarith)
  have hR := mertensWeightedRemainder_kernel_integrable ha
  have hL : (∫ t in Ioi a, -(1847/1000:ℝ)*mertensLogTailKernel t) ≤
      ∫ t in Ioi a, mertensWeightedRemainder t*mertensLogTailKernel t := by
    apply integral_mono_ae (hK.const_mul _) hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_mul_of_nonneg_right (mertensWeightedRemainder_bounds (ha.trans ht.le)).1
      (mertensLogTailKernel_nonneg (by linarith [ht.out]))
  have hU : (∫ t in Ioi a, mertensWeightedRemainder t*mertensLogTailKernel t) ≤
      ∫ t in Ioi a, -(337/1000:ℝ)*mertensLogTailKernel t := by
    apply integral_mono_ae hR (hK.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_mul_of_nonneg_right (mertensWeightedRemainder_bounds (ha.trans ht.le)).2
      (mertensLogTailKernel_nonneg (by linarith [ht.out]))
  rw [integral_mul_left, mertensLogTailKernel_integral (by linarith)] at hL hU
  rw [mertensPrimeError_tail_identity ha]
  ring_nf at hL hU
  constructor <;> (ring_nf; linarith)

end
end JacobsthalFormal
