import TwinJacobsthal.KernelPolynomialTails

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

def qContourLeadingCoefficient : ℝ := kernelLogMoment qContourNormalized 0/9
def qContourLinearCoefficient : ℝ :=
  (2*sixWheelEulerConstant/3-1/9)*kernelLogMoment qContourNormalized 0-
    kernelLogMoment qContourNormalized 1/9
def gContourLeadingCoefficient : ℝ := kernelLogMoment gContourCorrection 0/18
def gContourLogCoefficient : ℝ :=
  (2*sixWheelEulerConstant/3)*kernelLogMoment gContourCorrection 0-
    kernelLogMoment gContourCorrection 1/9
def gContourConstantCoefficient : ℝ :=
  T6EulerConstant*kernelLogMoment gContourCorrection 0-
    (2*sixWheelEulerConstant/3)*kernelLogMoment gContourCorrection 1+
    kernelLogMoment gContourCorrection 2/18

def Q6MainPolynomial (x : ℝ) : ℝ :=
  qContourLeadingCoefficient*x*Real.log x+qContourLinearCoefficient*x
def G2MainPolynomial (x : ℝ) : ℝ :=
  gContourLeadingCoefficient*(Real.log x)^2+gContourLogCoefficient*Real.log x+
    gContourConstantCoefficient

theorem Q6MainPolynomial_eq_moments (x : ℝ) :
    Q6MainPolynomial x=x*kernelPolynomialMain qContourNormalized 0 (1/9)
      (2*sixWheelEulerConstant/3-1/9) x := by
  unfold Q6MainPolynomial qContourLeadingCoefficient qContourLinearCoefficient kernelPolynomialMain
  ring

theorem G2MainPolynomial_eq_moments (x : ℝ) :
    G2MainPolynomial x=kernelPolynomialMain gContourCorrection (1/18)
      (2*sixWheelEulerConstant/3) T6EulerConstant x := by
  unfold G2MainPolynomial gContourLeadingCoefficient gContourLogCoefficient
    gContourConstantCoefficient kernelPolynomialMain
  ring

theorem Q6ConvolutionMain_normalized (x : ℝ) :
    Q6ConvolutionMain x=x*(∑ n ∈ contourBelow x, qContourNormalized n*
      contourLogPolynomial 0 (1/9) (2*sixWheelEulerConstant/3-1/9) (x/(n:ℝ))) := by
  rw [Q6ConvolutionMain, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  unfold qContourNormalized D6LogMain contourLogPolynomial
  ring

theorem G2ConvolutionMain_logPolynomial (x : ℝ) :
    G2ConvolutionMain x=∑ n ∈ contourBelow x, gContourCorrection n*
      contourLogPolynomial (1/18) (2*sixWheelEulerConstant/3) T6EulerConstant (x/(n:ℝ)) := by
  unfold G2ConvolutionMain T6LogPolynomial contourLogPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem qContourLeadingCoefficient_eulerProduct :
    qContourLeadingCoefficient=(1/9)*(∏' p : Nat.Primes, if 5≤(p:ℕ) then
      ((p:ℝ)-1)^2*((p:ℝ)^2+2)/((p:ℝ)^3*((p:ℝ)-2)) else 1) := by
  rw [qContourLeadingCoefficient, kernelLogMoment_zero,
    qContourNormalized_rational_eulerProduct.tprod_eq]
  ring

theorem gContourLeadingCoefficient_eulerProduct :
    gContourLeadingCoefficient=(1/18)*(∏' p : Nat.Primes, if 5≤(p:ℕ) then
      ((p:ℝ)-1)^2/((p:ℝ)*((p:ℝ)-2)) else 1) := by
  rw [gContourLeadingCoefficient, kernelLogMoment_zero,
    gContourCorrection_rational_eulerProduct.tprod_eq]
  ring

end
end TwinJacobsthal
