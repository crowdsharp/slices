import TwinJacobsthal.ContourPolynomialCoefficients

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

def qContourAsymptoticConstant : ℝ :=
  (44/9+contourLogPolynomialMajorant 0 (1/9) (2*sixWheelEulerConstant/3-1/9))*qContourWeightedMass
def gContourAsymptoticConstant : ℝ :=
  (44/3+contourLogPolynomialMajorant (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant)*gContourWeightedMass

theorem qContourAsymptoticConstant_nonneg : 0≤qContourAsymptoticConstant := by
  exact mul_nonneg (add_nonneg (by norm_num) (contourLogPolynomialMajorant_nonneg _ _ _))
    qContourWeightedMass_nonneg

theorem gContourAsymptoticConstant_nonneg : 0≤gContourAsymptoticConstant := by
  exact mul_nonneg (add_nonneg (by norm_num) (contourLogPolynomialMajorant_nonneg _ _ _))
    gContourWeightedMass_nonneg

theorem mul_neg_quarter_power {x : ℝ} (hx : 0<x) :
    x*x^(-(1/4:ℝ))=x^(3/4:ℝ) := by
  rw [show (3/4:ℝ)=1+(-(1/4)) by norm_num, Real.rpow_add hx, Real.rpow_one]

theorem Q6ConvolutionMain_polynomial_error {x : ℝ} (hx : 0<x) :
    |Q6ConvolutionMain x-Q6MainPolynomial x| ≤
      contourLogPolynomialMajorant 0 (1/9) (2*sixWheelEulerConstant/3-1/9)*
        x^(3/4:ℝ)*qContourWeightedMass := by
  rw [Q6ConvolutionMain_normalized, Q6MainPolynomial_eq_moments, ← mul_sub,
    abs_mul, abs_of_pos hx]
  have h := kernelPolynomial_strict_error qContourNormalized qContourNormalized_zero
    qContourNormalized_quarter_summable 0 (1/9) (2*sixWheelEulerConstant/3-1/9) hx
  rw [qContourNormalized_quarter_mass] at h
  apply (mul_le_mul_of_nonneg_left h hx.le).trans_eq
  calc
    _ = contourLogPolynomialMajorant 0 (1/9) (2*sixWheelEulerConstant/3-1/9)*
        (x*x^(-(1/4:ℝ)))*qContourWeightedMass := by ring
    _ = _ := by rw [mul_neg_quarter_power hx]

theorem G2ConvolutionMain_polynomial_error {x : ℝ} (hx : 0<x) :
    |G2ConvolutionMain x-G2MainPolynomial x| ≤
      contourLogPolynomialMajorant (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant*
        x^(-(1/4:ℝ))*gContourWeightedMass := by
  rw [G2ConvolutionMain_logPolynomial, G2MainPolynomial_eq_moments]
  exact kernelPolynomial_strict_error gContourCorrection (by simp)
    gContourCorrection_weighted_summable (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant hx

/-- The complete Q6 expansion, with a proved finite (not numerically optimized) error constant. -/
theorem Q6_polynomial_error {x : ℝ} (hx : 0<x) :
    |Q6 x-Q6MainPolynomial x|≤qContourAsymptoticConstant*x^(3/4:ℝ) := by
  calc
    _ ≤ |Q6 x-Q6ConvolutionMain x|+|Q6ConvolutionMain x-Q6MainPolynomial x| := abs_sub_le _ _ _
    _ ≤ (44/9)*x^(3/4:ℝ)*qContourWeightedMass+
        contourLogPolynomialMajorant 0 (1/9) (2*sixWheelEulerConstant/3-1/9)*
          x^(3/4:ℝ)*qContourWeightedMass :=
      add_le_add (Q6_convolution_main_error hx) (Q6ConvolutionMain_polynomial_error hx)
    _ = _ := by unfold qContourAsymptoticConstant; ring

/-- The complete G2 expansion with the paper's quarter-power decay rate. -/
theorem G2_polynomial_error {x : ℝ} (hx : 0<x) :
    |G2 x-G2MainPolynomial x|≤gContourAsymptoticConstant*x^(-(1/4:ℝ)) := by
  calc
    _ ≤ |G2 x-G2ConvolutionMain x|+|G2ConvolutionMain x-G2MainPolynomial x| := abs_sub_le _ _ _
    _ ≤ (44/3)*x^(-(1/4:ℝ))*gContourWeightedMass+
        contourLogPolynomialMajorant (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant*
          x^(-(1/4:ℝ))*gContourWeightedMass :=
      add_le_add (G2_convolution_main_error hx) (G2ConvolutionMain_polynomial_error hx)
    _ = _ := by unfold gContourAsymptoticConstant; ring

theorem Q6_polynomial_bounds {x : ℝ} (hx : 0<x) :
    Q6MainPolynomial x-qContourAsymptoticConstant*x^(3/4:ℝ)≤Q6 x ∧
      Q6 x≤Q6MainPolynomial x+qContourAsymptoticConstant*x^(3/4:ℝ) := by
  have h := abs_le.mp (Q6_polynomial_error hx)
  constructor <;> linarith

theorem G2_polynomial_bounds {x : ℝ} (hx : 0<x) :
    G2MainPolynomial x-gContourAsymptoticConstant*x^(-(1/4:ℝ))≤G2 x ∧
      G2 x≤G2MainPolynomial x+gContourAsymptoticConstant*x^(-(1/4:ℝ)) := by
  have h := abs_le.mp (G2_polynomial_error hx)
  constructor <;> linarith

end
end TwinJacobsthal
