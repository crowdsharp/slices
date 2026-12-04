import Goldbach.CubicJ0Quarter114
import Goldbach.J0DonorBridge143
import Mathlib.Analysis.Polynomial.Basic
import Pass76Main
import Pass76Divisor
import Pass75Mass


namespace TwinBrunSieve.Certificate110Donor
open Filter Topology
set_option maxHeartbeats 2000000

/- The first two declarations of Pass76Bridge, reused locally so this donor
transfer does not import unrelated count and weighted-sieve developments. -/
private noncomputable abbrev retainedRemainderFactor : ℝ :=
  (10503/10000)*kernelAbsoluteMass (2/5)

private theorem retained_actual_remainder {u : ℝ} (hu : 0 < u) :
    |Certificate76.actualSieveError u| ≤ retainedRemainderFactor*u^(-(2/5:ℝ)) :=
  fiveRoughJ_two_fifths_bound hu
    (fun _ hx => Certificate76.actual_divisor_error_all_positive hx)

/-- The existing Goldbach quarter-power theorem transferred to our actual
inclusive rational five-rough divisor sum, with no new numeric assumption. -/
theorem actual_fiveRough_quarter_error {W : ℝ} (hW : 0<W) :
    |(fiveRoughJ W:ℝ)-TwinJacobsthal.G2MainPolynomial W| ≤
      (408/25)*W^(-(1/4:ℝ)) := by
  rw [← Goldbach.ArithmeticSupports.J0Inclusive_eq_fiveRoughJ143]
  exact Goldbach.CubicJ0Tail.inclusive_quarter_error hW

/- Adapted from Goldbach PolynomialUniqueness149 / ImprovedRemainder150.
The original proof is reused with our current unconditional remainder, avoiding
replacement of any older TwinBrunSieve module. Original sources are archived. -/

private theorem quadratic_log_unique_from149 {a b c a' b' c' : ℝ}
    (h : Tendsto (fun x : ℝ =>
      (a*(Real.log x)^2+b*Real.log x+c)-(a'*(Real.log x)^2+b'*Real.log x+c'))
        atTop (𝓝 0)) : a=a' ∧ b=b' ∧ c=c' := by
  let P : Polynomial ℝ := Polynomial.C (a-a')*Polynomial.X^2+
    Polynomial.C (b-b')*Polynomial.X+Polynomial.C (c-c')
  have hp : Tendsto (fun t : ℝ => P.eval t) atTop (𝓝 0) := by
    have he := h.comp Real.tendsto_exp_atTop
    convert he using 1
    funext t
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Function.comp_apply,Real.log_exp]
    ring
  have hz : P=0 := Polynomial.leadingCoeff_eq_zero.mp ((Polynomial.tendsto_nhds_iff P).mp hp).1
  have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hz
  have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hz
  have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hz
  simp only [P,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    Polynomial.coeff_X,Polynomial.coeff_C,Polynomial.coeff_zero] at h2 h1 h0
  norm_num at h2 h1 h0
  exact ⟨sub_eq_zero.mp h2,sub_eq_zero.mp h1,sub_eq_zero.mp h0⟩

theorem actual_polynomial_eq_donor (u : ℝ) :
    Certificate76.actualSievePolynomialAt u=TwinJacobsthal.G2MainPolynomial u := by
  have hactual : Tendsto Certificate76.actualSieveError atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun v : ℝ => retainedRemainderFactor*v^(-(2/5:ℝ)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      simpa only [Real.norm_eq_abs] using retained_actual_remainder hv
    · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)).const_mul
        retainedRemainderFactor
  have hdonor : Tendsto (fun v : ℝ => (fiveRoughJ v:ℝ)-TwinJacobsthal.G2MainPolynomial v)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun v : ℝ => (408/25:ℝ)*v^(-(1/4:ℝ)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
      simpa only [Real.norm_eq_abs] using actual_fiveRough_quarter_error hv
    · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul (408/25:ℝ)
  have he : Tendsto (fun v : ℝ => Certificate76.actualSievePolynomialAt v-
      TwinJacobsthal.G2MainPolynomial v) atTop (𝓝 0) := by
    have h := hdonor.sub hactual
    convert h using 1
    · funext v
      unfold Certificate76.actualSieveError
      ring
    · simp
  simp only [Certificate76.actualSievePolynomialAt_coefficients,
    TwinJacobsthal.G2MainPolynomial] at he
  have hc := quadratic_log_unique_from149 he
  rw [Certificate76.actualSievePolynomialAt_coefficients]
  unfold TwinJacobsthal.G2MainPolynomial
  rw [hc.1,hc.2.1,hc.2.2]

/-- The quarter-power donor now bounds the retained exact error definition. -/
theorem actual_error_quarter {u : ℝ} (hu : 0<u) :
    |Certificate76.actualSieveError u| ≤ (408/25)*u^(-(1/4:ℝ)) := by
  rw [Certificate76.actualSieveError,actual_polynomial_eq_donor]
  exact actual_fiveRough_quarter_error hu

/-- Preserve the established two-fifths bound and take the better actual-error
estimate. This minimum is distinct from the donor's23/25 polynomial band. -/
theorem actual_error_minimum {u : ℝ} (hu : 0<u) :
    |Certificate76.actualSieveError u| ≤
      min ((35437122/100000)*u^(-(2/5:ℝ))) ((408/25)*u^(-(1/4:ℝ))) := by
  apply le_min _ (actual_error_quarter hu)
  apply (retained_actual_remainder hu).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu.le _)
  dsimp [retainedRemainderFactor]
  linarith only [Certificate75.absolute_mass_upper]

end TwinBrunSieve.Certificate110Donor
