import Pass110.LogBounds

namespace Subcubic.Pass110

/-- Two terms of the logarithm series give a summable error for the scan. -/
theorem log_step_bounds {x : ℝ} (hx : 2 ≤ x) :
    (2*x^2-x-4)/(2*x^3) ≤ Real.log (x+1)-Real.log x ∧
    Real.log (x+1)-Real.log x ≤ (2*x^2-x+4)/(2*x^3) := by
  have hx0 : 0 < x := by linarith
  have hi : 0 < 1/x := by positivity
  have hi2 : 1/x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hx
  have ha : |-(1/x)| = 1/x := by rw [abs_neg,abs_of_pos hi]
  have hh := Real.abs_log_sub_add_sum_range_le (x:=- (1/x)) (by rw [ha]; linarith : |-(1/x)| < 1) 2
  have he : 1 - -(1/x) = (x+1)/x := by field_simp
  rw [ha,he,Real.log_div (by linarith) hx0.ne'] at hh
  norm_num [Finset.sum_range_succ] at hh
  have hden : 0 < 1-1/x := by linarith
  have herr : (1/x)^3/(1-1/x) ≤ 2*(1/x)^3 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg (pow_nonneg hi.le 3) (show 0 ≤ 1-2*(1/x) by linarith)]
  have h1 := (abs_le.mp hh).1
  have h2 := (abs_le.mp hh).2
  have a : (2*x^2-x-4)/(2*x^3) = 1/x-(1/x)^2/2-2*(1/x)^3 := by field_simp; ring
  have b : (2*x^2-x+4)/(2*x^3) = 1/x-(1/x)^2/2+2*(1/x)^3 := by field_simp; ring
  rw [a,b]
  simp only [one_div,inv_pow] at herr ⊢
  constructor <;> linarith only [h1,h2,herr]

end Subcubic.Pass110
