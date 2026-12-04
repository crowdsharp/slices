import JacobsthalFormal.PrimeFactorialUpperV216
import JacobsthalFormal.PrimePowerUpperLogsV215

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal

noncomputable section

theorem primePowerUpper_log36288 : Real.log 36288 ≤ (21/2:ℝ) := by
  have h := primePowerUpperLog36288_bounds.2
  linarith

end
end JacobsthalFormal
