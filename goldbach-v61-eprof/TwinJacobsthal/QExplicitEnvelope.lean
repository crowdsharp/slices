import TwinJacobsthal.QMassNumericalCertificates

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

theorem qMassPartialProduct_256_upper : qMassPartialProduct 256≤(49/5:ℝ) := by
  have hc : ((∏ n ∈ Finset.range 256, qMassRationalTerm n (qMassRootHundredths n) : ℚ):ℝ)≤(49/5:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr qMassProduct_256_certificate
  exact (qMassPartialProduct_le_certificate 256 qMassRootHundredths qMassRootHundredths_certificate).trans hc

theorem qContourWeightedMass_upper : qContourWeightedMass≤(1911/100:ℝ) := by
  have h := qContourWeightedMass_partial_upper
  have hm := qMassPartialProduct_256_upper
  linarith

/-- An explicit error constant for the already identified Q6 polynomial. -/
def qExplicitErrorConstant : ℝ := (5/4)*qContourWeightedMass

theorem qExplicitErrorConstant_nonneg : 0≤qExplicitErrorConstant := by
  exact mul_nonneg (by norm_num) qContourWeightedMass_nonneg

theorem qExplicitErrorConstant_upper : qExplicitErrorConstant≤(1911/80:ℝ) := by
  unfold qExplicitErrorConstant
  linarith [qContourWeightedMass_upper]

theorem qExplicitErrorConstant_paper_upper : qExplicitErrorConstant≤(239836/10000:ℝ) :=
  qExplicitErrorConstant_upper.trans (by norm_num)

/-- The sharp numerical remainder applies at every positive real argument. -/
theorem Q6_explicit_polynomial_error {x : ℝ} (hx : 0<x) :
    |Q6 x-Q6MainPolynomial x|≤(1911/80)*x^(3/4:ℝ) := by
  exact (Q6_polynomial_error_five_fourths hx).trans
    (mul_le_mul_of_nonneg_right qExplicitErrorConstant_upper (Real.rpow_nonneg hx.le _))

/-- The manuscript envelope, with its actual leading and linear coefficients. -/
theorem Q6_paper_coefficient_envelope {x : ℝ} (hx : 0<x) :
    Q6 x≤qContourLeadingCoefficient*x*Real.log x+qContourLinearCoefficient*x+
      (239836/10000)*x^(3/4:ℝ) := by
  have h := (abs_le.mp (Q6_explicit_polynomial_error hx)).2
  have hp := Real.rpow_nonneg hx.le (3/4:ℝ)
  unfold Q6MainPolynomial at h
  nlinarith

/-- Stronger certified numerical coefficients, uniformly for every x >= 1. -/
theorem Q6_explicit_numerical_envelope {x : ℝ} (hx : 1≤x) :
    Q6 x≤(15085973/100000000)*x*Real.log x+(422300/1000000)*x+
      (1911/80)*x^(3/4:ℝ) := by
  have h := (abs_le.mp (Q6_explicit_polynomial_error (show 0<x by linarith))).2
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right qContourLeadingCoefficient_enclosure.2 (show 0≤x by linarith))
    (Real.log_nonneg hx)
  have hb := mul_le_mul_of_nonneg_right qContourLinearCoefficient_upper (show 0≤x by linarith)
  unfold Q6MainPolynomial at h
  linarith

/-- Lemma 3.1(2)'s fully numerical all-x Q6 upper envelope. -/
theorem Q6_paper_numerical_envelope {x : ℝ} (hx : 1≤x) :
    Q6 x≤(15086313/100000000)*x*Real.log x+(422460/1000000)*x+
      (239836/10000)*x^(3/4:ℝ) := by
  have h := Q6_explicit_numerical_envelope hx
  have hx0 : 0≤x := by linarith
  have hl := Real.log_nonneg hx
  have hp := Real.rpow_nonneg hx0 (3/4:ℝ)
  have ha := mul_nonneg hx0 hl
  nlinarith

end
end TwinJacobsthal
