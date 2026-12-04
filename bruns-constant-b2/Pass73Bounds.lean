import Pass73Constant
import Pass73FullFloor
import Pass73LowerProduct

namespace TwinBrunSieve.Certificate73
open Certificate70
attribute [local irreducible] twinPrefix eulerConstant BrunTitchmarsh.coprimeBasePrimes
theorem constant_lower : (1320323219607:ℝ)/10^12 ≤ twinConstant := by
  have h := donor_prefix_lower (N:=3001999) (by decide)
  rw [floored_all] at h
  have ht := (finite_prefix_enclosure (N:=3001999) (by decide)).1
  rw [eulerConstant_eq_manuscript] at ht
  norm_num only [Nat.cast_ofNat] at h ht
  linarith only [ht,h]

theorem leading_upper : kernelMoment 0/2 ≤ (63115858372:ℝ)/10^12 := by
  rw [laurent_leading_coefficient]
  apply (div_le_iff₀ (mul_pos (by norm_num) twinConstant_pos)).2
  linarith only [constant_lower]
end TwinBrunSieve.Certificate73
