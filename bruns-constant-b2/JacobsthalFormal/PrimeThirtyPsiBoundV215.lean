import JacobsthalFormal.PrimeThirtyAsymptoticV215

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

theorem primeThirty_log6_lower : (3/2:ℝ)≤Real.log 6 := by
  rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h2 := primePowerUpperLog2_bounds.1
  have h3 := primePowerUpperLog3_bounds.1
  linarith

end
end JacobsthalFormal
