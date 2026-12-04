import TwinJacobsthal.ContourPolynomialAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

theorem Q6_polynomial_isBigO :
    (fun x : ℝ => Q6 x-Q6MainPolynomial x) =O[atTop] (fun x : ℝ => x^(3/4:ℝ)) := by
  apply IsBigO.of_bound qContourAsymptoticConstant
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] using Q6_polynomial_error hx

theorem G2_polynomial_isBigO :
    (fun x : ℝ => G2 x-G2MainPolynomial x) =O[atTop] (fun x : ℝ => x^(-(1/4:ℝ))) := by
  apply IsBigO.of_bound gContourAsymptoticConstant
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] using G2_polynomial_error hx

theorem Q6_normalized_polynomial_error {x : ℝ} (hx : 0<x) :
    |Q6 x/x-qContourLeadingCoefficient*Real.log x-qContourLinearCoefficient| ≤
      qContourAsymptoticConstant*x^(-(1/4:ℝ)) := by
  calc
    _ = |(Q6 x-Q6MainPolynomial x)/x| := by
      apply congrArg abs
      unfold Q6MainPolynomial
      field_simp [hx.ne']
      ring
    _ = |Q6 x-Q6MainPolynomial x|/x := by rw [abs_div, abs_of_pos hx]
    _ ≤ (qContourAsymptoticConstant*x^(3/4:ℝ))/x :=
      div_le_div_of_nonneg_right (Q6_polynomial_error hx) hx.le
    _ = _ := by
      rw [← mul_neg_quarter_power hx]
      field_simp [hx.ne']
      ring

theorem G2_polynomial_remainder_tendsto :
    Tendsto (fun x : ℝ => G2 x-G2MainPolynomial x) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun x : ℝ => gContourAsymptoticConstant*x^(-(1/4:ℝ)))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simpa only [Real.norm_eq_abs] using G2_polynomial_error hx
  · simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul gContourAsymptoticConstant

theorem Q6_normalized_polynomial_tendsto :
    Tendsto (fun x : ℝ => Q6 x/x-qContourLeadingCoefficient*Real.log x)
      atTop (𝓝 qContourLinearCoefficient) := by
  have hz : Tendsto (fun x : ℝ => Q6 x/x-qContourLeadingCoefficient*Real.log x-
      qContourLinearCoefficient) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun x : ℝ => qContourAsymptoticConstant*x^(-(1/4:ℝ)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      simpa only [Real.norm_eq_abs] using Q6_normalized_polynomial_error hx
    · simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul qContourAsymptoticConstant
  simpa only [sub_add_cancel, zero_add] using hz.add_const qContourLinearCoefficient

theorem G2_constant_coefficient_tendsto :
    Tendsto (fun x : ℝ => G2 x-gContourLeadingCoefficient*(Real.log x)^2-
      gContourLogCoefficient*Real.log x) atTop (𝓝 gContourConstantCoefficient) := by
  have h := G2_polynomial_remainder_tendsto.add_const gContourConstantCoefficient
  simpa only [G2MainPolynomial, sub_add_eq_sub_sub, sub_add_cancel, zero_add] using h

theorem qContourLinearCoefficient_unique {B : ℝ}
    (h : Tendsto (fun x : ℝ => Q6 x/x-qContourLeadingCoefficient*Real.log x) atTop (𝓝 B)) :
    B=qContourLinearCoefficient := tendsto_nhds_unique h Q6_normalized_polynomial_tendsto

theorem gContourConstantCoefficient_unique {C : ℝ}
    (h : Tendsto (fun x : ℝ => G2 x-gContourLeadingCoefficient*(Real.log x)^2-
      gContourLogCoefficient*Real.log x) atTop (𝓝 C)) :
    C=gContourConstantCoefficient := tendsto_nhds_unique h G2_constant_coefficient_tendsto

end
end TwinJacobsthal
