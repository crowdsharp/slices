import Pass72EulerFinite
import Pass70Euler
import Pass72Endpoints

namespace TwinBrunSieve.Certificate72
open Certificate70
theorem twin_constant_lower : (132032285770:ℝ)/10^11 ≤ twinConstant := by
  change _ ≤ eulerConstant
  exact constant_lower_of_prefix (finite_prefix_enclosure (N:=1800005) (by decide)).1 prefix_lower_1800005

theorem leading_upper : kernelMoment 0/2 ≤ (6311587568:ℝ)/10^11 := by
  rw [laurent_leading_coefficient]
  exact reciprocal_upper twinConstant_pos twin_constant_lower
end TwinBrunSieve.Certificate72


