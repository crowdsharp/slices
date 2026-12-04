import TwinJacobsthal.ContourKernelTails

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- Transfer a core error through a strict finite convolution using an absolute kernel mass. -/
theorem contour_convolution_error_bound (f : ℕ → ℝ) (F P : ℝ → ℝ)
    {C s x : ℝ} (hC : 0≤C) (hx : 0<x)
    (hf : Summable (kernelAbsWeight f (-s)))
    (herr : ∀ y, 1≤y → |F y-P y|≤C*y^s) :
    |∑ d ∈ contourBelow x, f d*(F (x/(d:ℝ))-P (x/(d:ℝ)))| ≤
      C*x^s*(∑' n : ℕ, kernelAbsWeight f (-s) n) := by
  have hCs : 0≤C*x^s := mul_nonneg hC (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ ∑ d ∈ contourBelow x, |f d*(F (x/(d:ℝ))-P (x/(d:ℝ)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ contourBelow x, (C*x^s)*kernelAbsWeight f (-s) d := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := mem_contourBelow.mp hd
      have hd0 : (0:ℝ)<d := by exact_mod_cast hd'.1
      have hratio : 1≤x/(d:ℝ) := (one_le_div hd0).mpr hd'.2.le
      rw [abs_mul]
      calc
        |f d| * |F (x/(d:ℝ))-P (x/(d:ℝ))| ≤ |f d| * (C*(x/(d:ℝ))^s) :=
          mul_le_mul_of_nonneg_left (herr _ hratio) (abs_nonneg _)
        _ = (C*x^s)*kernelAbsWeight f (-s) d := by
          rw [Real.div_rpow hx.le hd0.le, kernelAbsWeight, Real.rpow_neg hd0.le]
          ring
    _ = (C*x^s)*(∑ d ∈ contourBelow x, kernelAbsWeight f (-s) d) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hf.sum_le_tsum _ (fun n _ => kernelAbsWeight_nonneg f (-s) n)) hCs

theorem D6_log_error_three_quarters {x : ℝ} (hx : 1≤x) :
    |D6 x-D6LogMain x|≤(44/9)*x^(3/4:ℝ) := by
  apply (D6_log_error_sqrt hx).trans
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2:ℝ)≤3/4)) (by norm_num)

theorem T6_log_error_quarter {x : ℝ} (hx : 1≤x) :
    |T6 x-(T6LogPolynomial x+T6EulerConstant)|≤(44/3)*x^(-(1/4:ℝ)) := by
  have hx0 : 0≤x := by linarith
  have h := T6_log_error hx
  rw [← sub_sub] 
  apply h.trans
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hx0]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : -(1/2:ℝ)≤ -(1/4))) (by norm_num)

def Q6ConvolutionMain (x : ℝ) : ℝ :=
  ∑ d ∈ contourBelow x, qContourCorrection d*D6LogMain (x/(d:ℝ))

def G2ConvolutionMain (x : ℝ) : ℝ :=
  ∑ d ∈ contourBelow x, gContourCorrection d*(T6LogPolynomial (x/(d:ℝ))+T6EulerConstant)

/-- The desired Q error exponent is already valid for the finite convolution main term. -/
theorem Q6_convolution_main_error {x : ℝ} (hx : 0<x) :
    |Q6 x-Q6ConvolutionMain x|≤(44/9)*x^(3/4:ℝ)*qContourWeightedMass := by
  rw [Q6_convolution, Q6ConvolutionMain, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact contour_convolution_error_bound qContourCorrection D6 D6LogMain
    (by norm_num) hx qContourCorrection_weighted_summable
    (fun _ hy => D6_log_error_three_quarters hy)

/-- The desired G error exponent is already valid for the finite convolution main term. -/
theorem G2_convolution_main_error {x : ℝ} (hx : 0<x) :
    |G2 x-G2ConvolutionMain x|≤(44/3)*x^(-(1/4:ℝ))*gContourWeightedMass := by
  rw [G2_convolution, G2ConvolutionMain, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hs : Summable (kernelAbsWeight gContourCorrection (-(-(1/4:ℝ)))) := by
    simpa only [neg_neg] using gContourCorrection_weighted_summable
  simpa only [neg_neg, gContourWeightedMass] using
    contour_convolution_error_bound gContourCorrection T6
      (fun t => T6LogPolynomial t+T6EulerConstant)
      (C:=44/3) (s:=-(1/4)) (by norm_num) hx hs (fun _ hy => T6_log_error_quarter hy)

end
end TwinJacobsthal
