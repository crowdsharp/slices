import JacobsthalFormal.MertensCanonicalTailIdentityV224

/-! A quantitative rate transfer with its hypothesis displayed explicitly.
This does not assert the stronger weighted-prime estimate required to apply it
on the paper's entire RS tail. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

private theorem neg_inv_log_sq_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => -1/(2*(Real.log x)^2))
      (1/(t*(Real.log t)^3)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  convert (hasDerivAt_const t (-(1:ℝ))).div
    (((Real.hasDerivAt_log ht0).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hL)) using 1 <;>
    (try simp only [Pi.pow_apply]) <;> field_simp <;> ring

private theorem neg_inv_log_sq_tendsto :
    Tendsto (fun x : ℝ => -1/(2*(Real.log x)^2)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_log_atTop.const_div_atTop (1:ℝ)).pow 2).const_mul (-(1/2:ℝ))
  norm_num at h
  convert h using 1
  funext t
  ring

theorem mertensLogCubicKernel_integrable {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => 1/(t*(Real.log t)^3)) (Ioi a) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => neg_inv_log_sq_deriv (ha.trans_le ht))
    (fun t ht => by
      have htp : 1 < t := ha.trans ht
      have hlog := Real.log_pos htp
      have ht0 : 0 < t := by linarith
      positivity)
    neg_inv_log_sq_tendsto

theorem mertensLogCubicKernel_integral {a : ℝ} (ha : 1 < a) :
    (∫ t : ℝ in Ioi a, 1/(t*(Real.log t)^3)) = 1/(2*(Real.log a)^2) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht => neg_inv_log_sq_deriv (ha.trans_le ht))
    (fun t ht => by
      have htp : 1 < t := ha.trans ht
      have hlog := Real.log_pos htp
      have ht0 : 0 < t := by linarith
      positivity)
    neg_inv_log_sq_tendsto
  simpa only [zero_sub, neg_div, neg_neg] using h

/-- Conditional transfer: a K/log(t) weighted remainder gives a
3K/(2 log(a)^2) bound for the canonical harmonic error. -/
theorem mertensPrimeError_bound_of_weighted_rate {a c K : ℝ}
    (ha : 36288 ≤ a)
    (hR : ∀ t : ℝ, a ≤ t → |mertensWeightedRemainder t-c| ≤ K/Real.log t) :
    |supportPrimeError mertensPrimeConstant a| ≤ 3*K/(2*(Real.log a)^2) := by
  have ha1 : 1 < a := by linarith
  have hLp : 0 < Real.log a := Real.log_pos ha1
  have hi : |∫ t in Ioi a, (mertensWeightedRemainder t-c)*mertensLogTailKernel t| ≤
      K/(2*(Real.log a)^2) := by
    have h := norm_integral_le_of_norm_le ((mertensLogCubicKernel_integrable ha1).const_mul K)
      (f := fun t => (mertensWeightedRemainder t-c)*mertensLogTailKernel t) ?_
    · rw [MeasureTheory.integral_const_mul, mertensLogCubicKernel_integral ha1] at h
      simpa only [Real.norm_eq_abs, mul_one_div] using h
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := ha1.trans ht
      have hk := mertensLogTailKernel_nonneg ht1
      have hb := mul_le_mul_of_nonneg_right (hR t ht.le) hk
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
      convert hb using 1
      dsimp [mertensLogTailKernel]
      ring
  rw [mertensPrimeError_shifted_tail_identity ha c]
  calc
    |(mertensWeightedRemainder a-c)/Real.log a -
        ∫ t in Ioi a, (mertensWeightedRemainder t-c)*mertensLogTailKernel t| ≤
      |(mertensWeightedRemainder a-c)/Real.log a| +
        |∫ t in Ioi a, (mertensWeightedRemainder t-c)*mertensLogTailKernel t| := abs_sub _ _
    _ ≤ (K/Real.log a)/Real.log a + K/(2*(Real.log a)^2) := by
      apply add_le_add _ hi
      rw [abs_div, abs_of_pos hLp]
      exact div_le_div_of_nonneg_right (hR a le_rfl) hLp.le
    _ = 3*K/(2*(Real.log a)^2) := by ring

/-- A concrete sufficient weighted estimate for the RS upper tail.
The estimate hR remains a separate, unproved quantitative obligation. -/
theorem mertensPrimeError_RS_upper_of_weighted_rate {a c : ℝ}
    (ha : 36288 ≤ a)
    (hR : ∀ t : ℝ, a ≤ t → |mertensWeightedRemainder t-c| ≤ (1/3)/Real.log t) :
    supportPrimeError mertensPrimeConstant a ≤ 1/(2*(Real.log a)^2) := by
  have h := mertensPrimeError_bound_of_weighted_rate ha hR
  norm_num at h
  convert (le_abs_self _).trans h using 1 <;> ring

end
end JacobsthalFormal
