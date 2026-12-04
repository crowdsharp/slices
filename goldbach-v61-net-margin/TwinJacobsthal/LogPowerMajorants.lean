import TwinJacobsthal.ContourKernelEulerProducts
import TwinJacobsthal.ContourConvolutionErrors

namespace TwinJacobsthal
noncomputable section

theorem log_le_four_quarter_power {x : ℝ} (hx : 1≤x) :
    Real.log x ≤ 4*x^(1/4:ℝ) := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/4:ℝ))
  rw [Real.log_rpow hx0] at h
  linarith

theorem log_le_eight_eighth_power {x : ℝ} (hx : 1≤x) :
    Real.log x ≤ 8*x^(1/8:ℝ) := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1/8:ℝ))
  rw [Real.log_rpow hx0] at h
  linarith

theorem log_sq_le_sixtyfour_quarter_power {x : ℝ} (hx : 1≤x) :
    (Real.log x)^2 ≤ 64*x^(1/4:ℝ) := by
  have hx0 : 0≤x := by linarith
  have h := log_le_eight_eighth_power hx
  have hlog := Real.log_nonneg hx
  have hr := Real.rpow_nonneg hx0 (1/8:ℝ)
  have he : (x^(1/8:ℝ))^2=x^(1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  nlinarith [sq_nonneg (8*x^(1/8:ℝ)-Real.log x)]

theorem abs_log_le_four_quarter_power {x : ℝ} (hx : 1≤x) :
    |Real.log x| ≤ 4*x^(1/4:ℝ) := by
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  exact log_le_four_quarter_power hx

/-- A polynomial in the logarithm; the argument is positive in the analytic applications. -/
def contourLogPolynomial (a b c x : ℝ) : ℝ :=
  a*(Real.log x)^2+b*Real.log x+c

def contourLogPolynomialMajorant (a b c : ℝ) : ℝ := 64*|a|+4*|b|+|c|

theorem contourLogPolynomialMajorant_nonneg (a b c : ℝ) :
    0≤contourLogPolynomialMajorant a b c := by unfold contourLogPolynomialMajorant; positivity

theorem contourLogPolynomial_inverse_bound (a b c : ℝ) {u : ℝ} (hu : 1≤u) :
    |contourLogPolynomial a b c u⁻¹| ≤
      contourLogPolynomialMajorant a b c*u^(1/4:ℝ) := by
  have hp : 1≤u^(1/4:ℝ) := Real.one_le_rpow hu (by norm_num)
  have hlog := abs_log_le_four_quarter_power hu
  have hsq := log_sq_le_sixtyfour_quarter_power hu
  unfold contourLogPolynomial
  rw [Real.log_inv]
  calc
    _ ≤ |a*(-Real.log u)^2|+|b*(-Real.log u)|+|c| :=
      (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ = |a| *(Real.log u)^2+|b| *|Real.log u|+|c| := by
      rw [abs_mul, abs_mul, abs_neg, neg_sq, abs_of_nonneg (sq_nonneg (Real.log u))]
    _ ≤ |a| *(64*u^(1/4:ℝ))+|b| *(4*u^(1/4:ℝ))+|c| *u^(1/4:ℝ) := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)))
        (by simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg c))
    _ = _ := by unfold contourLogPolynomialMajorant; ring

end
end TwinJacobsthal
