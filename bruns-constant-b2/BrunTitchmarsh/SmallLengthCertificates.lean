import BrunTitchmarsh.SmallPrimeEnvelope
import BrunTitchmarsh.ConstantCountCell

/-! Exact rational certificates for 1<y≤50. Integer envelope tables use `decide`; rational inequalities use `norm_num`. -/
namespace BrunTitchmarsh

def smallLogUpper (n : ℕ) : ℚ := logNatUpper n (certificateLogExponent n) 6

theorem smallLogUpper_sound {n : ℕ} (hn : 0 < n) :
    Real.log n ≤ (smallLogUpper n : ℝ) :=
  logNatUpper_sound (certificateLogExponent_sound hn) 6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

end BrunTitchmarsh
