import Goldbach.J0AnalyticEnvelope
import TwinJacobsthal.GMassNumericalCertificates
import TwinJacobsthal.T6ConstantNumerics

namespace Goldbach.CubicJ0Tail
open ArithmeticSupports TwinJacobsthal
noncomputable section

theorem correction_mass_le : gContourWeightedMass ≤ (204/25 : ℝ) := by
  linarith [gContourWeightedMass_partial_upper, gMassPartialProduct_4096_upper]

end
end Goldbach.CubicJ0Tail
