import Pass89Constant
import Pass88Uniform

namespace TwinBrunSieve.Certificate90
open Certificate76

theorem manuscript_quadratic_coefficient :
    (6311583:ℝ)/10^8 < actualSieveA2 ∧ actualSieveA2 < (6311585:ℝ)/10^8 := by
  change _ < kernelMoment 0/2 ∧ kernelMoment 0/2 < _
  rw [laurent_leading_coefficient]
  have hp : 0 < 12*twinConstant := mul_pos (by norm_num) twinConstant_pos
  obtain ⟨lo,hi⟩ := Certificate89.manuscript_constant_interval
  constructor
  · apply (lt_div_iff₀ hp).2
    linarith only [hi]
  · apply (div_lt_iff₀ hp).2
    linarith only [lo]

end TwinBrunSieve.Certificate90
