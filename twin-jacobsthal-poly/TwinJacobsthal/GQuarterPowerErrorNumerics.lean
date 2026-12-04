import TwinJacobsthal.GMassNumericalCertificates
import TwinJacobsthal.GGlobalErrorTransfer
import TwinJacobsthal.GConstantCoefficientNumerics

namespace TwinJacobsthal
noncomputable section

/-- The entire infinite weighted mass is included, not just a prime truncation. -/
theorem gContourWeightedMass_upper : gContourWeightedMass≤(204/25:ℝ) := by
  have h := gContourWeightedMass_partial_upper
  linarith [gMassPartialProduct_4096_upper]

/-- Stronger than the manuscript's 18.3771 quarter-power constant. -/
theorem G2_quarter_power_error_explicit {x : ℝ} (hx : 0<x) :
    |G2 x-G2MainPolynomial x|≤(408/25)*x^(-(1/4:ℝ)) := by
  have h := G2_polynomial_error_two_mass hx
  have hm := mul_le_mul_of_nonneg_right gContourWeightedMass_upper (Real.rpow_nonneg hx.le (-(1/4:ℝ)))
  linarith

theorem G2_paper_quarter_power_error {x : ℝ} (hx : 1≤x) :
    |G2 x-G2MainPolynomial x|≤(183771/10000)*x^(-(1/4:ℝ)) := by
  have h := G2_quarter_power_error_explicit (show 0<x by linarith)
  have hp := Real.rpow_nonneg (show 0≤x by linarith) (-(1/4:ℝ))
  nlinarith

theorem G2_explicit_polynomial_bounds {x : ℝ} (hx : 0<x) :
    G2MainPolynomial x-(408/25)*x^(-(1/4:ℝ))≤G2 x ∧
    G2 x≤G2MainPolynomial x+(408/25)*x^(-(1/4:ℝ)) := by
  have h := abs_le.mp (G2_quarter_power_error_explicit hx)
  constructor <;> linarith

/-- A numerical two-sided envelope; the separate uniform 1.0334 bound is not used. -/
theorem G2_numerical_quarter_power_envelope {x : ℝ} (hx : 1≤x) :
    (6311570/100000000)*(Real.log x)^2+(51636958/100000000)*Real.log x+48120/100000-
      (408/25)*x^(-(1/4:ℝ))≤G2 x ∧
    G2 x≤(6311729/100000000)*(Real.log x)^2+(51647055/100000000)*Real.log x+56956/100000+
      (408/25)*x^(-(1/4:ℝ)) := by
  have h := G2_explicit_polynomial_bounds (show 0<x by linarith)
  have ha := gContourLeadingCoefficient_enclosure
  have hb := gContourLogCoefficient_enclosure
  have hc := gContourConstantCoefficient_enclosure
  have hL := Real.log_nonneg hx
  have hal := mul_le_mul_of_nonneg_right ha.1 (sq_nonneg (Real.log x))
  have hau := mul_le_mul_of_nonneg_right ha.2 (sq_nonneg (Real.log x))
  have hbl := mul_le_mul_of_nonneg_right hb.1 hL
  have hbu := mul_le_mul_of_nonneg_right hb.2 hL
  unfold G2MainPolynomial at h
  constructor <;> linarith

/-- The uniform error is already below the paper's target on the whole infinite tail. -/
theorem G2_uniform_error_large {x : ℝ} (hx : 65536≤x) :
    |G2 x-G2MainPolynomial x|≤(51/50:ℝ) := by
  have h := G2_quarter_power_error_explicit (show 0<x by linarith)
  have hp := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<65536) hx
    (by norm_num : (-(1/4):ℝ)≤0)
  have he : (65536:ℝ)^(-(1/4:ℝ))=1/16 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤65536),show (65536:ℝ)=16^4 by norm_num]
    have hroot : ((16:ℝ)^4)^(1/4:ℝ)=16 := by
      simpa using Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ)≤16) (by decide : (4:ℕ)≠0)
    rw [hroot]
    norm_num
  rw [he] at hp
  linarith

/-- Explicit reduction of the remaining minimum-bound claim to a bounded real interval. -/
theorem G2_paper_error_of_bounded_range
    (hfinite : ∀ x : ℝ,1≤x → x<65536 → |G2 x-G2MainPolynomial x|≤(10334/10000:ℝ))
    {x : ℝ} (hx : 1≤x) :
    |G2 x-G2MainPolynomial x|≤min (10334/10000) ((183771/10000)*x^(-(1/4:ℝ))) := by
  apply le_min
  · by_cases h : x<65536
    · exact hfinite x hx h
    · exact (G2_uniform_error_large (le_of_not_gt h)).trans (by norm_num)
  · exact G2_paper_quarter_power_error hx

end
end TwinJacobsthal
