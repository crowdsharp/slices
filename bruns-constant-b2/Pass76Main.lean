import Pass76Polynomial
import TwinBrunSieve.StieltjesNumericCertificate

namespace TwinBrunSieve.Certificate76
open MeasureTheory
set_option maxHeartbeats 2000000

noncomputable def actualSievePolynomialAt (u : ℝ) : ℝ :=
  kernelLaurentPolynomial (2*Real.eulerMascheroniConstant) (Real.eulerMascheroniConstant^2-2*firstStieltjesConstant) (Real.log u)

noncomputable def actualSieveError (u : ℝ) : ℝ := (fiveRoughJ u : ℝ)-actualSievePolynomialAt u

noncomputable def weightedSieveMain (θ Q : ℝ) : ℝ :=
  actualSievePolynomialAt Q*linearWeight θ 1-
    ∫ u in (1 : ℝ)..Q, actualSievePolynomialAt u*linearWeightSlope θ (u/Q)/Q

theorem linearWeightSlope_abs_bound {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hv : 0 ≤ v) :
    |linearWeightSlope θ v| ≤ 1/θ := by
  have hd := kernelDenom_pos hθ hθ2 hv
  have hdL : 2*θ ≤ kernelDenom θ v := by
    unfold kernelDenom
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ2.le) hv]
  rw [abs_of_nonpos (linearWeightSlope_nonpos hθ hθ2 hv)]
  unfold linearWeightSlope
  rw [show -(-4*θ/(kernelDenom θ v)^2) = 4*θ/(kernelDenom θ v)^2 by ring]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) hθ).mpr
  nlinarith [(sq_le_sq₀ (by linarith : 0 ≤ 2*θ) hd.le).mpr hdL]

theorem actualSievePolynomialAt_continuousOn :
    ContinuousOn actualSievePolynomialAt (Set.Ioi 0) := by
  unfold actualSievePolynomialAt kernelLaurentPolynomial
  fun_prop (disch := aesop)

theorem actualSievePolynomial_scaledSlope_integrable {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    IntervalIntegrable (fun u : ℝ => actualSievePolynomialAt u*linearWeightSlope θ (u/Q)/Q)
      volume 1 Q := by
  have hQ0 : 0 < Q := by linarith
  have hp := actualSievePolynomialAt_continuousOn.mono
    (show Set.Icc 1 Q ⊆ Set.Ioi (0 : ℝ) by intro u hu; exact lt_of_lt_of_le zero_lt_one hu.1)
  have hs := (scaledWeightSlope_continuousOn hθ hθ2 hQ0).mono
    (show Set.Icc 1 Q ⊆ Set.Ici (0 : ℝ) by intro u hu; exact zero_le_one.trans hu.1)
  simpa only [mul_div_assoc] using (hp.mul hs).intervalIntegrable_of_Icc hQ

theorem actualSieveError_scaledSlope_integrable {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    IntervalIntegrable (fun u : ℝ => actualSieveError u*linearWeightSlope θ (u/Q)/Q)
      volume 1 Q := by
  have h := (fiveRoughJ_mul_scaledSlope_integrable hθ hθ2 hQ).sub
    (actualSievePolynomial_scaledSlope_integrable hθ hθ2 hQ)
  simpa only [actualSieveError,sub_mul,sub_div] using h

/-- The exact weighted error has no unproved summation or integrability premise. -/
theorem weightedFiveRoughJ_error_identity {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    weightedFiveRoughJ θ Q-weightedSieveMain θ Q =
      actualSieveError Q*linearWeight θ 1-
        ∫ u in (1 : ℝ)..Q, actualSieveError u*linearWeightSlope θ (u/Q)/Q := by
  rw [weightedFiveRoughJ_abel hθ hθ2 hQ]
  unfold weightedSieveMain actualSieveError
  simp only [sub_mul,sub_div]
  rw [intervalIntegral.integral_sub (fiveRoughJ_mul_scaledSlope_integrable hθ hθ2 hQ)
    (actualSievePolynomial_scaledSlope_integrable hθ hθ2 hQ)]
  ring
noncomputable def actualSieveA2 : ℝ := kernelMoment 0/2
noncomputable def actualSieveA1 : ℝ := 2*Real.eulerMascheroniConstant*kernelMoment 0-kernelMoment 1
noncomputable def actualSieveA0 : ℝ := kernelMoment 2/2-
  2*Real.eulerMascheroniConstant*kernelMoment 1+(Real.eulerMascheroniConstant^2-2*firstStieltjesConstant)*kernelMoment 0
theorem actualSievePolynomialAt_coefficients (u : ℝ) :
    actualSievePolynomialAt u = actualSieveA2*(Real.log u)^2+
      actualSieveA1*Real.log u+actualSieveA0 := rfl

/-- Exact change of variables, with neither integrability nor cutoff assumptions hidden. -/
theorem integral_scaled_unit {Q : ℝ} (hQ : 0 < Q) (F : ℝ → ℝ) :
    (∫ u in (1 : ℝ)..Q, F u/Q) = ∫ v in (1/Q)..1, F (Q*v) := by
  rw [intervalIntegral.integral_div]
  have h := intervalIntegral.integral_comp_mul_left (a:=1/Q) (b:=1) F hQ.ne'
  rw [show Q*(1/Q)=1 by field_simp,mul_one,smul_eq_mul] at h
  simpa only [div_eq_mul_inv,mul_comm] using h.symm

theorem weightedSieveMain_eq_polynomialAbelMain {θ Q : ℝ} (hQ : 1 ≤ Q) :
    weightedSieveMain θ Q = polynomialAbelMain θ Q actualSieveA2 actualSieveA1 actualSieveA0 := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < 1/Q := one_div_pos.mpr hQ0
  have hq1 : 1/Q ≤ 1 := (div_le_iff₀ hQ0).mpr (by linarith)
  have hi : (∫ u in (1 : ℝ)..Q, actualSievePolynomialAt u*linearWeightSlope θ (u/Q)/Q) =
      ∫ v in (1/Q)..1, quadraticLog actualSieveA2 actualSieveA1 actualSieveA0 (Real.log Q) v*
        linearWeightSlope θ v := by
    rw [integral_scaled_unit hQ0]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hq1] at hv
    have hv0 : 0 < v := hq0.trans_le hv.1
    dsimp only
    rw [show Q*v/Q=v by field_simp,actualSievePolynomialAt_coefficients,
      Real.log_mul hQ0.ne' hv0.ne']
    rfl
  unfold weightedSieveMain polynomialAbelMain
  rw [hi,actualSievePolynomialAt_coefficients]
end TwinBrunSieve.Certificate76
