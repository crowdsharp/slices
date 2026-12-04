import Pass76Moment
import Pass76Divisor
import Pass76Normalization
import Pass75Mass
import Pass75Coefficient
import TwinBrunSieve.RationalLogCertificates
import Pass74Shift
import Pass70Transfer
import Pass70Identification

namespace TwinBrunSieve.Certificate76
open MeasureTheory

noncomputable abbrev remainderFactor : ℝ := (10503/10000)*kernelAbsoluteMass (2/5)

theorem actual_remainder {u : ℝ} (hu : 0 < u) :
    |actualSieveError u| ≤ remainderFactor*u^(-(2/5:ℝ)) :=
  fiveRoughJ_two_fifths_bound hu (fun _ hx => actual_divisor_error_all_positive hx)

theorem actual_weight_mass : linearWeight (111/100) 1 + weightedErrorMoment (111/100) =
    Certificate75.abelWeightMass := by
  unfold Certificate75.abelWeightMass weightedErrorMoment
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hv
  dsimp only
  unfold weightedErrorDensity
  rw [(linearWeight_hasDerivAt (by norm_num : (0:ℝ)<111/100) (by norm_num) hv.1).deriv]
  rfl

theorem actual_abel_lower {Q : ℝ} (hQ : 1 ≤ Q) :
    actualSieveA2*(Real.log Q)^2 +
    (actualSieveA1-2*actualSieveA2*linearKernelIntegral (111/100))*Real.log Q +
    (actualSieveA0-actualSieveA1*linearKernelIntegral (111/100)-
      2*actualSieveA2*linearKernelLogIntegral (111/100)) -
    (2*actualSieveA2+actualSieveA0)/((111/100)*Q) -
    remainderFactor*Q^(-(2/5:ℝ))*Certificate75.abelWeightMass ≤ weightedFiveRoughJ (111/100) Q := by
  have hb : 0 ≤ actualSieveA1 := le_trans (by norm_num) Certificate72.linear_coefficient_enclosure.1
  have hc : 0 ≤ actualSieveA0 := le_trans (by norm_num) Certificate72.constant_coefficient_enclosure.1
  have hp := polynomialAbelMain_lower (a := actualSieveA2) (by norm_num : (0:ℝ) < 111/100) (by norm_num) hQ
    laurent_leading_coefficient_pos.le hb hc
  change _ ≤ polynomialAbelMain _ _ actualSieveA2 actualSieveA1 actualSieveA0 at hp
  rw [← weightedSieveMain_eq_polynomialAbelMain hQ] at hp
  have he := (abs_le.mp (weightedFiveRoughJ_sharp_error_bound (M := remainderFactor)
    (mul_nonneg (by norm_num) (kernelAbsoluteMass_nonneg (2/5))) (fun _ hu => actual_remainder hu)
    (by norm_num : (0:ℝ) < 111/100) (by norm_num) hQ)).1
  rw [actual_weight_mass] at he
  linarith only [hp,he]

end TwinBrunSieve.Certificate76
