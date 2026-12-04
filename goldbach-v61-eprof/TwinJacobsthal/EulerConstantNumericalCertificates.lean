import TwinJacobsthal.RationalLogEnclosures
import TwinJacobsthal.EulerConstantAcceleration

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem harmonic_1024_precise_lower_certificate :
    (7509175672278/1000000000000:ℚ)≤harmonic 1024 := by decide +kernel

theorem harmonic_1024_precise_upper_certificate :
    harmonic 1024≤(7509175672279/1000000000000:ℚ) := by decide +kernel

theorem log_three_precise_lower_certificate :
    (1098612288/1000000000:ℚ)≤rationalLogLowerPrecise 3 2 20 := by decide +kernel

theorem log_three_precise_upper_certificate :
    rationalLogUpperPrecise 3 2 20≤(1098612290/1000000000:ℚ) := by decide +kernel

end TwinJacobsthal
