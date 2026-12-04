import JacobsthalFormal.MertensWeightedAnalyticLimitV224
import JacobsthalFormal.MertensWeightedRateTransferV224

/-! An unconditional inverse-cubic logarithmic error at the canonical prime
Mertens constant. The explicit coefficient is coarse; the sharp RS/BJS
constants on their prescribed starting ranges are not asserted here. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

/-- A convenient standard-log form of the proved weighted-prime estimate. -/
theorem mertensWeightedRemainder_analytic_log_sq_bound {a : ℝ} (ha : 2*Real.exp 1 ≤ a) :
    |mertensWeightedRemainder a-mertensWeightedAnalyticConstant| ≤
      6*primeThetaLogDecayConstant/(Real.log a)^2 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have hL : 1 ≤ Real.log (a/2) := by
    have h : Real.exp 1 ≤ a/2 := by linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h
  have hLp : 0 < Real.log (a/2) := by linarith
  have hlp : 0 < Real.log a := Real.log_pos ha1
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have heq : Real.log a = Real.log (a/2)+Real.log 2 := by
    rw [Real.log_div ha0.ne' (by norm_num)]
    ring
  have hl : Real.log a ≤ 2*Real.log (a/2) := by rw [heq]; linarith
  have hs : (Real.log a)^2 ≤ 4*(Real.log (a/2))^2 := by
    have h := mul_self_le_mul_self hlp.le hl
    nlinarith only [h]
  have hpow : (Real.log (a/2))^2 ≤ (Real.log (a/2))^3 := by
    have h := mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log (a/2)))
    nlinarith only [h]
  have hC := primeThetaLogDecayConstant_pos.le
  have hb := div_le_div_of_nonneg_left hC (pow_pos hLp 2) hpow
  calc
    _ ≤ primeThetaLogDecayConstant/(Real.log (a/2))^3+
        primeThetaLogDecayConstant/(2*(Real.log (a/2))^2) :=
      mertensWeightedRemainder_analytic_error_bound ha
    _ ≤ primeThetaLogDecayConstant/(Real.log (a/2))^2+
        primeThetaLogDecayConstant/(2*(Real.log (a/2))^2) := add_le_add_right hb _
    _ = 3*primeThetaLogDecayConstant/(2*(Real.log (a/2))^2) := by ring
    _ ≤ 6*primeThetaLogDecayConstant/(Real.log a)^2 := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2*(Real.log (a/2))^2) (pow_pos hlp 2)).mpr
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3*primeThetaLogDecayConstant by positivity)
      nlinarith only [hm]

/-- The old conditional rate-transfer theorem now has a proved, quantitative
weighted premise for the actual sums, with coefficient depending on a. -/
theorem mertensWeightedRemainder_uniform_analytic_rate {a t : ℝ}
    (ha : 2*Real.exp 1 ≤ a) (hat : a ≤ t) :
    |mertensWeightedRemainder t-mertensWeightedAnalyticConstant| ≤
      (6*primeThetaLogDecayConstant/Real.log a)/Real.log t := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have ha1 : 1 < a := by linarith
  have ht1 : 1 < t := ha1.trans_le hat
  have hl : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) hat
  have hC := primeThetaLogDecayConstant_pos
  have hb := div_le_div_of_nonneg_left (show 0 ≤ 6*primeThetaLogDecayConstant by positivity)
    (Real.log_pos ha1) hl
  have hb' := div_le_div_of_nonneg_right hb (Real.log_pos ht1).le
  exact (mertensWeightedRemainder_analytic_log_sq_bound (ha.trans hat)).trans (by
    convert hb' using 1
    ring)

/-- A substantive unconditional harmonic-tail rate at the already identified
canonical Mertens constant. This is not the sharp numerical RS coefficient. -/
theorem mertensPrimeError_analytic_log_cube_bound {a : ℝ} (ha : 36288 ≤ a) :
    |supportPrimeError mertensPrimeConstant a| ≤ 9*primeThetaLogDecayConstant/(Real.log a)^3 := by
  have hstart : 2*Real.exp 1 ≤ a := by
    have h := Real.exp_one_lt_d9
    linarith
  have h := mertensPrimeError_bound_of_weighted_rate
    (c := mertensWeightedAnalyticConstant) (K := 6*primeThetaLogDecayConstant/Real.log a) ha
    (fun t ht => mertensWeightedRemainder_uniform_analytic_rate hstart ht)
  exact h.trans_eq (by ring)

end
end JacobsthalFormal
