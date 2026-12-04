import Goldbach.J0EndpointTransfer
import TwinJacobsthal.ContourPolynomialCoefficients

/-! The companion's proved polynomial expansion now applies to the actual
inclusive J0 sum. The finite error constant remains symbolic; no unverified
numerical replacement of it is made here. -/
open scoped Topology
open Filter Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem G2MainPolynomial_continuousAt {W : ℝ} (hW : W ≠ 0) :
    ContinuousAt TwinJacobsthal.G2MainPolynomial W := by
  unfold TwinJacobsthal.G2MainPolynomial
  exact ((continuousAt_const.mul ((Real.continuousAt_log hW).pow 2)).add
    (continuousAt_const.mul (Real.continuousAt_log hW))).add continuousAt_const

end ArithmeticSupports
end Goldbach
