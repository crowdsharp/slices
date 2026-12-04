import TwinJacobsthal.ContourKernelConvergence

namespace TwinJacobsthal
noncomputable section

def gContourWeightedMass : ℝ := ∑' n : ℕ, kernelAbsWeight gContourCorrection (1/4) n

end
end TwinJacobsthal
