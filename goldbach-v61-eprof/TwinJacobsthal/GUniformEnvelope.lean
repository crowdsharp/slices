import TwinJacobsthal.GUniformCertificate122

namespace TwinJacobsthal
noncomputable section

/-- All real cutoffs in the finite range, including integer jumps and both endpoints. -/
theorem G2_uniform_error_finite {x : ℝ} (hx : 1≤x) (hu : x≤65536) :
    |G2 x-G2MainPolynomial x|≤1 :=
  gUniformPrefix_65536.2 x hx hu

/-- Full-domain uniform error, stronger than the manuscript's 1.0334. -/
theorem G2_uniform_error_explicit {x : ℝ} (hx : 1≤x) :
    |G2 x-G2MainPolynomial x|≤(51/50:ℝ) := by
  by_cases h : x≤65536
  · exact (G2_uniform_error_finite hx h).trans (by norm_num)
  · exact G2_uniform_error_large (le_of_not_ge h)

/-- Both numerical error components hold simultaneously for every real x>=1. -/
theorem G2_error_min_explicit {x : ℝ} (hx : 1≤x) :
    |G2 x-G2MainPolynomial x|≤min (51/50) ((408/25)*x^(-(1/4:ℝ))) :=
  le_min (G2_uniform_error_explicit hx) (G2_quarter_power_error_explicit (by linarith))

/-- The complete error bound in Lemma 3.2(2), without a finite-range premise. -/
theorem G2_paper_error_complete {x : ℝ} (hx : 1≤x) :
    |G2 x-G2MainPolynomial x|≤min (10334/10000) ((183771/10000)*x^(-(1/4:ℝ))) := by
  apply G2_paper_error_of_bounded_range _ hx
  intro y hy hyN
  exact (G2_uniform_error_finite hy hyN.le).trans (by norm_num)

/-- The paper's expansion, using the established moment-defined coefficients. -/
theorem G2_paper_expansion_complete {x : ℝ} (hx : 1≤x) :
    ∃ E : ℝ,
      G2 x=gContourLeadingCoefficient*(Real.log x)^2+
        gContourLogCoefficient*Real.log x+gContourConstantCoefficient+E ∧
      |E|≤min (10334/10000) ((183771/10000)*x^(-(1/4:ℝ))) := by
  refine ⟨G2 x-G2MainPolynomial x,?_,G2_paper_error_complete hx⟩
  unfold G2MainPolynomial
  ring

/-- A fully numerical two-sided envelope with the stronger minimum error. -/
theorem G2_numerical_min_envelope {x : ℝ} (hx : 1≤x) :
    (6311570/100000000)*(Real.log x)^2+(51636958/100000000)*Real.log x+48120/100000-
      min (51/50) ((408/25)*x^(-(1/4:ℝ)))≤G2 x ∧
    G2 x≤(6311729/100000000)*(Real.log x)^2+(51647055/100000000)*Real.log x+56956/100000+
      min (51/50) ((408/25)*x^(-(1/4:ℝ))) := by
  have hp := G2_polynomial_rational_bounds (Real.log_nonneg hx) (le_refl (Real.log x)) (le_refl (Real.log x))
  have he := abs_le.mp (G2_error_min_explicit hx)
  constructor <;> linarith

/-- Coefficient enclosures and the complete error estimate for the same polynomial. -/
theorem G2_paper_envelope_complete {x : ℝ} (hx : 1≤x) :
    ((6311565/100000000:ℝ)≤gContourLeadingCoefficient ∧ gContourLeadingCoefficient≤6311776/100000000) ∧
    ((51636850/100000000:ℝ)≤gContourLogCoefficient ∧ gContourLogCoefficient≤51648088/100000000) ∧
    ((478201/1000000:ℝ)≤gContourConstantCoefficient ∧ gContourConstantCoefficient≤579020/1000000) ∧
    |G2 x-G2MainPolynomial x|≤min (10334/10000) ((183771/10000)*x^(-(1/4:ℝ))) :=
  ⟨G2_paper_coefficient_intervals.1,G2_paper_coefficient_intervals.2.1,
    G2_paper_coefficient_intervals.2.2,G2_paper_error_complete hx⟩

end
end TwinJacobsthal
