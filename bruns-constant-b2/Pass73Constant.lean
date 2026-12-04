import Pass73FullFold
import Pass73Product
import Pass70Identification
import TwinBrunSieve.LaurentPrimeCoefficients

namespace TwinBrunSieve.Certificate73
open Certificate70
attribute [local irreducible] twinPrefix eulerConstant BrunTitchmarsh.coprimeBasePrimes
theorem constant_upper : twinConstant ≤ (1320323659423013638:ℝ)/10^18 := by
  have h := donor_prefix_upper (N:=3001999) (by decide)
  rw [rounded_all] at h
  have ht := (finite_prefix_enclosure (N:=3001999) (by decide)).2
  rw [eulerConstant_eq_manuscript] at ht
  norm_num only [Nat.cast_ofNat] at h
  linarith only [ht,h]

theorem constant_upper_v31 : twinConstant < (132032366:ℝ)/10^8 := by
  linarith only [constant_upper]

theorem leading_lower : (631158373:ℝ)/10^10 ≤ kernelMoment 0/2 := by
  rw [laurent_leading_coefficient]
  apply (le_div_iff₀ (mul_pos (by norm_num) twinConstant_pos)).2
  linarith only [constant_upper]
end TwinBrunSieve.Certificate73
