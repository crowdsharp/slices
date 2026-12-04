import TwinJacobsthal.KernelPolynomialMain

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

def gContourLeadingCoefficient : ℝ := kernelLogMoment gContourCorrection 0/18
def gContourLogCoefficient : ℝ :=
  (2*sixWheelEulerConstant/3)*kernelLogMoment gContourCorrection 0-
    kernelLogMoment gContourCorrection 1/9
def gContourConstantCoefficient : ℝ :=
  T6EulerConstant*kernelLogMoment gContourCorrection 0-
    (2*sixWheelEulerConstant/3)*kernelLogMoment gContourCorrection 1+
    kernelLogMoment gContourCorrection 2/18

def G2MainPolynomial (x : ℝ) : ℝ :=
  gContourLeadingCoefficient*(Real.log x)^2+gContourLogCoefficient*Real.log x+
    gContourConstantCoefficient

theorem G2MainPolynomial_eq_moments (x : ℝ) :
    G2MainPolynomial x=kernelPolynomialMain gContourCorrection (1/18)
      (2*sixWheelEulerConstant/3) T6EulerConstant x := by
  unfold G2MainPolynomial gContourLeadingCoefficient gContourLogCoefficient
    gContourConstantCoefficient kernelPolynomialMain
  ring

end
end TwinJacobsthal
