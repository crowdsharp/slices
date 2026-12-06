import JacobsthalFormal.ZetaSharpenedPerronMertensV225

/-! Additive extension of the canonical Abel identity to every a >= 2e.
The numerical Möbius sharpening of the coefficient is a separate obligation.
The unconditional specialization here uses the frozen Pass 06 sharp constant. -/
set_option autoImplicit false
namespace JacobsthalFormal.V5Transfer
open MeasureTheory intervalIntegral Filter Set
open scoped Topology
noncomputable section

private theorem start_gt_one {a : ℝ} (ha : 2 * Real.exp 1 ≤ a) : 1 < a := by
  have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)
  linarith

/-- Absolute convergence on the full domain of the weighted analytic bound. -/
theorem weighted_kernel_integrable_two_exp {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    IntegrableOn (fun t => mertensWeightedRemainder t * mertensLogTailKernel t) (Ioi a) := by
  have ha1 := start_gt_one ha
  have hK := mertensLogTailKernel_integrable ha1
  have hm : Measurable mertensLogTailKernel :=
    measurable_const.div (measurable_id.mul (Real.measurable_log.pow_const 2))
  let K := 6*primeThetaLogDecayConstantSharp/(Real.log a)^2 + |mertensWeightedConstant|
  apply (hK.const_mul K).mono'
    (mertensWeightedRemainder_measurable.mul hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 := ha1.trans ht
  have hlog := Real.log_le_log (by linarith : 0 < a) ht.le
  have hlog2 : (Real.log a)^2 ≤ (Real.log t)^2 :=
    pow_le_pow_left₀ (Real.log_pos ha1).le hlog 2
  have hR : |mertensWeightedRemainder t| ≤ K := by
    calc
      _ = |(mertensWeightedRemainder t-mertensWeightedConstant)+mertensWeightedConstant| := by ring_nf
      _ ≤ |mertensWeightedRemainder t-mertensWeightedConstant|+|mertensWeightedConstant| := abs_add_le _ _
      _ ≤ 6*primeThetaLogDecayConstantSharp/(Real.log t)^2 + |mertensWeightedConstant| :=
        add_le_add (mertensWeightedRemainder_series_error_bound_sharp (ha.trans ht.le)) le_rfl
      _ ≤ K := add_le_add
        (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) primeThetaLogDecayConstantSharp_pos.le)
          (pow_pos (Real.log_pos ha1) 2) hlog2) le_rfl
  have hk := mertensLogTailKernel_nonneg ht1
  simpa only [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg hk] using
    mul_le_mul_of_nonneg_right hR hk

/-- The finite Abel identity and its proved limiting terms give the all-x tail. -/
theorem mertensPrimeError_tail_identity_two_exp {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    supportPrimeError mertensPrimeConstant a =
      mertensWeightedRemainder a/Real.log a -
      ∫ t in Ioi a, mertensWeightedRemainder t*mertensLogTailKernel t := by
  have hleft : Tendsto (fun b => mertensCenteredHarmonic b-mertensCenteredHarmonic a)
      atTop (𝓝 (mertensPrimeConstant-mertensCenteredHarmonic a)) :=
    mertensPrimeConstant_harmonic_tendsto.sub_const _
  have hright := (mertensWeightedRemainder_div_log_tendsto.sub_const
    (mertensWeightedRemainder a/Real.log a)).add
    (intervalIntegral_tendsto_integral_Ioi a
      (weighted_kernel_integrable_two_exp ha) tendsto_id)
  have heq : (fun b => mertensCenteredHarmonic b-mertensCenteredHarmonic a) =ᶠ[atTop]
      (fun b => mertensWeightedRemainder b/Real.log b -
        mertensWeightedRemainder a/Real.log a +
          ∫ t in a..b, mertensWeightedRemainder t*mertensLogTailKernel t) := by
    filter_upwards [eventually_ge_atTop a] with b hb
    exact mertensCenteredHarmonic_weighted_identity (start_gt_one ha) hb
  have he := tendsto_nhds_unique (hleft.congr' heq) hright
  dsimp [mertensCenteredHarmonic,supportPrimeError] at *
  linarith

/-- Constant centering cancels without a zero-free half-plane hypothesis. -/
theorem mertensPrimeError_shifted_tail_identity_two_exp {a : ℝ}
    (ha : 2*Real.exp 1 ≤ a) (c : ℝ) :
    supportPrimeError mertensPrimeConstant a =
      (mertensWeightedRemainder a-c)/Real.log a -
      ∫ t in Ioi a, (mertensWeightedRemainder t-c)*mertensLogTailKernel t := by
  have ha1 := start_gt_one ha
  have hi := integral_sub (weighted_kernel_integrable_two_exp ha)
    ((mertensLogTailKernel_integrable ha1).const_mul c)
  simp_rw [sub_mul]
  rw [hi,MeasureTheory.integral_const_mul,mertensLogTailKernel_integral ha1]
  rw [mertensPrimeError_tail_identity_two_exp ha]
  ring

/-- Rate transfer valid on the entire analytic domain; its rate premise is explicit. -/
theorem harmonic_bound_of_weighted_rate_two_exp {a c K : ℝ}
    (ha : 2*Real.exp 1 ≤ a)
    (hR : ∀ t : ℝ, a ≤ t → |mertensWeightedRemainder t-c| ≤ K/Real.log t) :
    |supportPrimeError mertensPrimeConstant a| ≤ 3*K/(2*(Real.log a)^2) := by
  have ha1 := start_gt_one ha
  have hLp := Real.log_pos ha1
  have hi : |∫ t in Ioi a, (mertensWeightedRemainder t-c)*mertensLogTailKernel t| ≤
      K/(2*(Real.log a)^2) := by
    have h := norm_integral_le_of_norm_le ((mertensLogCubicKernel_integrable ha1).const_mul K)
      (f := fun t => (mertensWeightedRemainder t-c)*mertensLogTailKernel t) ?_
    · rw [MeasureTheory.integral_const_mul,mertensLogCubicKernel_integral ha1] at h
      simpa only [Real.norm_eq_abs,mul_one_div] using h
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hk := mertensLogTailKernel_nonneg (ha1.trans ht)
      have hb := mul_le_mul_of_nonneg_right (hR t ht.le) hk
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk]
      convert hb using 1
      dsimp [mertensLogTailKernel]
      ring
  rw [mertensPrimeError_shifted_tail_identity_two_exp ha c]
  calc
    _ ≤ |(mertensWeightedRemainder a-c)/Real.log a| +
        |∫ t in Ioi a, (mertensWeightedRemainder t-c)*mertensLogTailKernel t| := abs_sub _ _
    _ ≤ (K/Real.log a)/Real.log a + K/(2*(Real.log a)^2) := by
      apply add_le_add _ hi
      rw [abs_div,abs_of_pos hLp]
      exact div_le_div_of_nonneg_right (hR a le_rfl) hLp.le
    _ = 3*K/(2*(Real.log a)^2) := by ring

/-- A generic coefficient bridge for the requested v5 coefficient once its weighted
bound is established. This theorem does not assert that missing numeric input. -/
theorem harmonic_cube_of_weighted_square {a c C : ℝ}
    (ha : 2*Real.exp 1 ≤ a) (hC : 0 ≤ C)
    (hR : ∀ t : ℝ, a ≤ t → |mertensWeightedRemainder t-c| ≤ 6*C/(Real.log t)^2) :
    |supportPrimeError mertensPrimeConstant a| ≤ 9*C/(Real.log a)^3 := by
  have ha1 := start_gt_one ha
  have hunif : ∀ t, a ≤ t → |mertensWeightedRemainder t-c| ≤
      (6*C/Real.log a)/Real.log t := by
    intro t ht
    have ht1 := ha1.trans_le ht
    have hl := Real.log_le_log (by linarith : 0 < a) ht
    have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6*C) (Real.log_pos ha1) hl
    exact (hR t ht).trans (by
      convert div_le_div_of_nonneg_right hb (Real.log_pos ht1).le using 1 <;> ring)
  exact (harmonic_bound_of_weighted_rate_two_exp ha hunif).trans_eq (by ring)

/-- Unconditional all-x specialization using the frozen Pass 06 sharp coefficient. -/
theorem harmonic_cube_pass06_two_exp {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    |supportPrimeError mertensPrimeConstant a| ≤
      9*primeThetaLogDecayConstantSharp/(Real.log a)^3 :=
  harmonic_cube_of_weighted_square ha primeThetaLogDecayConstantSharp_pos.le
    (fun _ ht => mertensWeightedRemainder_series_error_bound_sharp (ha.trans ht))

end
end JacobsthalFormal.V5Transfer
