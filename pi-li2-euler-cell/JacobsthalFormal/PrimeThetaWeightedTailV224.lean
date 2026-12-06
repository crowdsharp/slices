import JacobsthalFormal.PrimeThetaLogDecayV224
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Absolute convergence and an explicit tail bound for the actual prime
distribution error divided by t squared. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def primeThetaWeightedError (t : ℝ) : ℝ := (primeThetaSummatory t-t)/t^2

def primeThetaLogCubicKernel (t : ℝ) : ℝ := 1/(t*(Real.log (t/2))^3)

theorem primeThetaSummatory_measurable : Measurable primeThetaSummatory :=
  (measurable_of_countable (fun n : ℕ =>
    ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ))).comp Nat.measurable_floor

theorem primeThetaWeightedError_measurable : Measurable primeThetaWeightedError :=
  (primeThetaSummatory_measurable.sub measurable_id).div (measurable_id.pow_const 2)

theorem primeThetaWeightedError_bound {t : ℝ} (ht : 2*Real.exp 1 ≤ t) :
    |primeThetaWeightedError t| ≤ primeThetaLogDecayConstant*primeThetaLogCubicKernel t := by
  have ht0 : 0 < t := by have := Real.exp_pos 1; linarith
  have he : primeThetaWeightedError t = (primeThetaSummatory t/t-1)/t := by
    unfold primeThetaWeightedError
    field_simp [ne_of_gt ht0, pow_two]
  rw [he, abs_div, abs_of_pos ht0]
  exact (div_le_div_of_nonneg_right (primeThetaSummatory_log_cube_decay ht) ht0.le).trans_eq
    (by unfold primeThetaLogCubicKernel; ring)

private theorem log_half_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => Real.log (x/2)) (1/t) t := by
  convert (Real.hasDerivAt_log (show t/2 ≠ 0 by positivity)).comp t
    ((hasDerivAt_id t).div_const 2) using 1
  · funext y
    rfl
  · try simp only [id_eq]
    field_simp [ht.ne'] <;> ring

private theorem neg_inv_log_half_sq_deriv {t : ℝ} (ht : 2 < t) :
    HasDerivAt (fun x : ℝ => -1/(2*(Real.log (x/2))^2)) (primeThetaLogCubicKernel t) t := by
  have ht0 : 0 < t := by linarith
  have hL : Real.log (t/2) ≠ 0 := (Real.log_pos (by linarith : 1 < t/2)).ne'
  convert (hasDerivAt_const t (-(1:ℝ))).div
    (((log_half_deriv ht0).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hL)) using 1
  simp only [primeThetaLogCubicKernel, Pi.pow_apply]
  field_simp [ht0.ne', hL] <;> ring

private theorem neg_inv_log_half_sq_tendsto :
    Tendsto (fun x : ℝ => -1/(2*(Real.log (x/2))^2)) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have h := ((hlog.const_div_atTop (1:ℝ)).pow 2).const_mul (-(1/2:ℝ))
  norm_num at h
  convert h using 1
  funext t
  ring

theorem primeThetaLogCubicKernel_nonneg {t : ℝ} (ht : 2 < t) :
    0 ≤ primeThetaLogCubicKernel t := by
  have ht0 : 0 < t := by linarith
  have hL := Real.log_pos (show 1 < t/2 by linarith)
  unfold primeThetaLogCubicKernel
  positivity

theorem primeThetaLogCubicKernel_integrable {a : ℝ} (ha : 2 < a) :
    IntegrableOn primeThetaLogCubicKernel (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht => neg_inv_log_half_sq_deriv (ha.trans_le ht))
    (fun _ ht => primeThetaLogCubicKernel_nonneg (ha.trans ht))
    neg_inv_log_half_sq_tendsto

theorem primeThetaLogCubicKernel_integral {a : ℝ} (ha : 2 < a) :
    (∫ t in Ioi a, primeThetaLogCubicKernel t) = 1/(2*(Real.log (a/2))^2) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ ht => neg_inv_log_half_sq_deriv (ha.trans_le ht))
    (fun _ ht => primeThetaLogCubicKernel_nonneg (ha.trans ht))
    neg_inv_log_half_sq_tendsto
  simpa only [zero_sub, neg_div, neg_neg] using h

/-- Absolute convergence is proved using the actual prime-sum estimate. -/
theorem primeThetaWeightedError_integrable {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    IntegrableOn primeThetaWeightedError (Ioi a) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  apply ((primeThetaLogCubicKernel_integrable (show 2 < a by linarith)).const_mul
    primeThetaLogDecayConstant).mono' primeThetaWeightedError_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs] using primeThetaWeightedError_bound (ha.trans ht.le)

/-- An explicit bound for the absolute integral of the entire remaining tail. -/
theorem primeThetaWeightedError_absolute_tail_bound {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    (∫ t in Ioi a, |primeThetaWeightedError t|) ≤
      primeThetaLogDecayConstant/(2*(Real.log (a/2))^2) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have ha2 : 2 < a := by linarith
  have h := integral_mono_ae (primeThetaWeightedError_integrable ha).abs
    ((primeThetaLogCubicKernel_integrable ha2).const_mul primeThetaLogDecayConstant) ?_
  · rw [MeasureTheory.integral_const_mul, primeThetaLogCubicKernel_integral ha2] at h
    simpa only [mul_one_div] using h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact primeThetaWeightedError_bound (ha.trans ht.le)

theorem primeThetaWeightedError_tail_bound {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    |∫ t in Ioi a, primeThetaWeightedError t| ≤
      primeThetaLogDecayConstant/(2*(Real.log (a/2))^2) := by
  have h := norm_integral_le_integral_norm (f := primeThetaWeightedError) (μ := volume.restrict (Ioi a))
  simp only [Real.norm_eq_abs] at h
  exact h.trans (primeThetaWeightedError_absolute_tail_bound ha)

end
end JacobsthalFormal
