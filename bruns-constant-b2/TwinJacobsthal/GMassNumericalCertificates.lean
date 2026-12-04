import TwinJacobsthal.GMassCertificate15

namespace TwinJacobsthal
noncomputable section

theorem gMassPartialProduct_4096_upper : gMassPartialProduct 4096≤(34/5:ℝ) := by
  have h := gMassPartialUpper_4096
  norm_num at h
  linarith

end
end TwinJacobsthal
