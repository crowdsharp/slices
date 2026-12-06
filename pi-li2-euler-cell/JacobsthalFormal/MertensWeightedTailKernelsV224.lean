import JacobsthalFormal.MertensConstantIdentificationV224
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Absolutely convergent kernels for the canonical prime-harmonic error.
The weighted-prime remainder bounds used here are proved elementary estimates;
no quantitative prime number theorem is assumed. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- R(t) = sum_{p <= t} log(p)/p - log(t), with inclusive real endpoints. -/
def mertensWeightedRemainder (t : ℝ) : ℝ :=
  supportCumulative primeLogWeight t - Real.log t

/-- The positive Abel tail kernel. -/
def mertensLogTailKernel (t : ℝ) : ℝ := 1/(t*(Real.log t)^2)

theorem mertensWeightedRemainder_measurable : Measurable mertensWeightedRemainder :=
  (supportCumulative_measurable primeLogWeight).sub Real.measurable_log

theorem mertensWeightedRemainder_bounds {t : ℝ} (ht : 36288 ≤ t) :
    -(1847/1000:ℝ) ≤ mertensWeightedRemainder t ∧
      mertensWeightedRemainder t ≤ -(337/1000:ℝ) := by
  have hL := primeLogWeight_cumulative_lower (m := 47) (by norm_num)
    (show 1 ≤ t by linarith)
  have hU := primeLogWeight_cumulative_upper ht
  have hw := primeLogTailWidth47_upper
  dsimp [primeLogTailWidth] at hw
  dsimp [mertensWeightedRemainder]
  constructor <;> linarith

theorem mertensLogTailKernel_nonneg {t : ℝ} (ht : 1 < t) :
    0 ≤ mertensLogTailKernel t := by
  exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))

private theorem neg_inv_log_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => -(1/Real.log x)) (mertensLogTailKernel t) t := by
  change HasDerivAt (-(fun x : ℝ => 1 / Real.log x)) (mertensLogTailKernel t) t
  simpa only [neg_neg, mertensLogTailKernel] using (mertens_inv_log_hasDeriv ht).neg

theorem mertensLogTailKernel_integrable {a : ℝ} (ha : 1 < a) :
    IntegrableOn mertensLogTailKernel (Ioi a) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => neg_inv_log_deriv (ha.trans_le ht))
    (fun t ht => mertensLogTailKernel_nonneg (ha.trans ht))
  simpa only [neg_zero] using (Real.tendsto_log_atTop.const_div_atTop (1:ℝ)).neg

theorem mertensLogTailKernel_integral {a : ℝ} (ha : 1 < a) :
    (∫ t in Ioi a, mertensLogTailKernel t) = 1/Real.log a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht => neg_inv_log_deriv (ha.trans_le ht))
    (fun t ht => mertensLogTailKernel_nonneg (ha.trans ht))
    ((Real.tendsto_log_atTop.const_div_atTop (1:ℝ)).neg)
  simpa using h

/-- Absolute integrability is established before using an infinite tail integral. -/
theorem mertensWeightedRemainder_kernel_integrable {a : ℝ} (ha : 36288 ≤ a) :
    IntegrableOn (fun t => mertensWeightedRemainder t * mertensLogTailKernel t) (Ioi a) := by
  have hK := mertensLogTailKernel_integrable (show 1 < a by linarith)
  have hm : Measurable mertensLogTailKernel := by
    exact measurable_const.div (measurable_id.mul (Real.measurable_log.pow_const 2))
  apply (hK.const_mul (1847/1000:ℝ)).mono'
    (mertensWeightedRemainder_measurable.mul hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htn : 36288 ≤ t := ha.trans ht.le
  have hR := mertensWeightedRemainder_bounds htn
  have hRa : |mertensWeightedRemainder t| ≤ (1847/1000:ℝ) :=
    abs_le.mpr ⟨hR.1, by linarith [hR.2]⟩
  have hk := mertensLogTailKernel_nonneg (show 1 < t by linarith)
  simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg hk] using
    mul_le_mul_of_nonneg_right hRa hk

/-- The boundary term in finite Abel summation vanishes at infinity. -/
theorem mertensWeightedRemainder_div_log_tendsto :
    Tendsto (fun t => mertensWeightedRemainder t / Real.log t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := (Real.tendsto_log_atTop.const_div_atTop (1847/1000:ℝ)).eventually
    (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (36288:ℝ),he] with t ht he
  have hR := mertensWeightedRemainder_bounds ht
  have haR : |mertensWeightedRemainder t| ≤ (1847/1000:ℝ) :=
    abs_le.mpr ⟨hR.1,by linarith [hR.2]⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.log_pos (by linarith : 1 < t))]
  exact (div_le_div_of_nonneg_right haR (Real.log_nonneg (by linarith))).trans_lt he

end
end JacobsthalFormal
