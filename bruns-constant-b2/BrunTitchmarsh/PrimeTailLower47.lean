import JacobsthalFormal.PrimeTailInfiniteAbelV230
import JacobsthalFormal.PrimeThetaRealV216

namespace BrunTitchmarsh
open JacobsthalFormal Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Topology
set_option Elab.async false
set_option maxHeartbeats 0
noncomputable section

private theorem invSq_hasDeriv47 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => 1/x^2) (-2/t^3) t := by
  convert (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht) using 1
  field_simp
  ring

/-- An elementary lower tail, obtained from the already proved Chebyshev lower bound. -/
theorem prime_log_tail_theta_lower47 {M : ℝ} (hM : 36288 ≤ M) :
    (8999/5000 : ℝ)/M - supportCumulative primeThetaWeight M/M^2 ≤
      weightedPrimeCorrectionTail M := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 < M := by linarith
  have hlim : Tendsto (fun b : ℝ => (8999/5000 : ℝ)/M-
      (8999/5000 : ℝ)/b-supportCumulative primeThetaWeight M/M^2) atTop
      (𝓝 ((8999/5000 : ℝ)/M-supportCumulative primeThetaWeight M/M^2)) := by
    simpa using ((tendsto_const_nhds.sub (tendsto_id.const_div_atTop (8999/5000 : ℝ))).sub_const
      (supportCumulative primeThetaWeight M/M^2))
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop M] with b hb
  have hb0 : 0 < b := hM0.trans_le hb
  have hdf : ContinuousOn (fun t : ℝ => -2/t^3) (Icc M b) :=
    continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero 3 (by linarith [ht.1]))
  have hf : ∀ t ∈ Icc M b, DifferentiableAt ℝ (fun x : ℝ => 1/x^2) t :=
    fun t ht => (invSq_hasDeriv47 (by linarith [ht.1])).differentiableAt
  have hdfe : ContinuousOn (deriv (fun x : ℝ => 1/x^2)) (Icc M b) :=
    hdf.congr (fun t ht => (invSq_hasDeriv47 (by linarith [ht.1])).deriv)
  have habel := support_abel_error_identity primeThetaWeight (f := fun x : ℝ => 1/x^2)
    (G := fun _ => 0) hM0.le hb hf (fun _ _ => differentiableAt_const _) hdfe
    (by simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc M b)))
  simp only [deriv_const',mul_zero,intervalIntegral.integral_zero,zero_add,sub_zero] at habel
  have htheta : IntervalIntegrable (fun t : ℝ => 2*supportCumulative primeThetaWeight t/t^3) volume M b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    have hc : ContinuousOn (fun t : ℝ => 2/t^3) (Icc M b) :=
      continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero 3 (by linarith [ht.1]))
    convert (supportCumulative_integrable primeThetaWeight M b).continuousOn_mul hc isCompact_Icc using 1
    ext t
    ring
  have hei : (∫ t in M..b, deriv (fun x : ℝ => 1/x^2) t*supportCumulative primeThetaWeight t) =
      -(∫ t in M..b, 2*supportCumulative primeThetaWeight t/t^3) := by
    rw [← intervalIntegral.integral_neg]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    dsimp only
    rw [(invSq_hasDeriv47 (t := t) (by linarith [ht.1])).deriv]
    ring
  rw [hei] at habel
  have hsmall : IntervalIntegrable (fun t : ℝ => (8999/5000 : ℝ)/t^2) volume M b := by
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (by change t ≠ 0; linarith [ht.1]))).intervalIntegrable_of_Icc hb
  have hcompare := integral_mono_on hb hsmall htheta (fun t ht => by
    have ht0 : 0 < t := hM0.trans_le ht.1
    have hlo := primeThetaWeight_lower (hM.trans ht.1)
    apply (le_div_iff₀ (pow_pos ht0 3)).mpr
    have he : ((8999/5000 : ℝ)/t^2)*t^3=(8999/5000 : ℝ)*t := by field_simp; ring
    rw [he]
    linarith)
  have hsmallEq : (∫ t in M..b, (8999/5000 : ℝ)/t^2) = (8999/5000 : ℝ)/M-(8999/5000 : ℝ)/b := by
    have hd (t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun x : ℝ => -(8999/5000 : ℝ)/x)
        ((8999/5000 : ℝ)/t^2) t := by
      convert (hasDerivAt_const t (-(8999/5000 : ℝ))).div (hasDerivAt_id t) ht using 1 <;> field_simp [ht] <;> ring
    have h := integral_eq_sub_of_hasDerivAt (fun t ht => hd t (by rw [uIcc_of_le hb] at ht; linarith [ht.1])) hsmall
    convert h using 1 <;> ring
  rw [hsmallEq] at hcompare
  have hend : 0 ≤ (1/b^2)*supportCumulative primeThetaWeight b :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun p _ => primeThetaWeight_nonneg p))
  have hsum : (∑ p ∈ Finset.Ioc ⌊M⌋₊ ⌊b⌋₊, (1/(p : ℝ)^2)*primeThetaWeight p) ≤
      ∑ p ∈ Finset.Ioc ⌊M⌋₊ ⌊b⌋₊, mertensWeightedCorrection p := by
    apply Finset.sum_le_sum
    intro p hp
    by_cases hpP : p.Prime
    · simp only [primeThetaWeight,mertensWeightedCorrection,if_pos hpP]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
      have hp0 : (0 : ℝ)<p := by linarith
      have hpm : (0 : ℝ)<(p : ℝ)-1 := by linarith
      rw [one_div_mul_eq_div]
      apply div_le_div_of_nonneg_left (Real.log_nonneg hp1.le) (by positivity)
      nlinarith
    · simp [primeThetaWeight,mertensWeightedCorrection,hpP]
  rw [mertensWeightedCorrection_Ioc_eq_sub hb] at hsum
  have hnonneg := weightedPrimeCorrectionTail_nonneg b
  unfold weightedPrimeCorrectionTail at hnonneg ⊢
  have hstart : (1/M^2)*supportCumulative primeThetaWeight M=supportCumulative primeThetaWeight M/M^2 := by ring
  rw [hstart] at habel
  linarith

end
end BrunTitchmarsh
