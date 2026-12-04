import Pass72EulerEnd
import Pass70Identification

namespace TwinBrunSieve.Certificate72
theorem twin_constant_enclosure :
    (132032285770:ℝ)/10^11 ≤ twinConstant ∧ twinConstant ≤ (132032419387:ℝ)/10^11 :=
  ⟨twin_constant_lower,by norm_num only [show (10:ℝ)^11 = 100000000000 by norm_num]; exact Certificate70.manuscript_constant_bound⟩

theorem leading_coefficient_enclosure : (6311581179:ℝ)/10^11 ≤ kernelMoment 0/2 ∧
    kernelMoment 0/2 ≤ (6311587568:ℝ)/10^11 := by
  refine ⟨?_,leading_upper⟩
  rw [laurent_leading_coefficient]
  exact reciprocal_lower twinConstant_pos twin_constant_enclosure.2
end TwinBrunSieve.Certificate72
