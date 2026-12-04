import TwinJacobsthal.RationalLogUpper

open scoped BigOperators
namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact rational check used to bound Euler's constant. -/
theorem harmonic_1024_upper_certificate :
    harmonic 1024≤(7509176/1000000 : ℚ) := by decide +kernel

theorem log_three_upper_certificate :
    rationalLogUpper 3 2≤(1098618/1000000 : ℚ) := by decide +kernel

/-- The finite prime sum is bounded using rational logarithm majorants. -/
theorem qPrimeLogRationalUpper_256_certificate :
    (∑ n ∈ Finset.range 256, qPrimeLogRationalUpper n)≤(158657/1000000 : ℚ) := by
  decide +kernel

end TwinJacobsthal
