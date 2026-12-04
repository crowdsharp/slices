import V40Coefficients112

namespace TwinBrunSieve.Certificate112Counts
open Certificate112V40
open MeasureTheory Certificate76 Certificate111Quarter
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem v40_cutoff_ge_one {y : ℝ} (hy : v40Scale ≤ y) : 1 ≤ v40Cutoff y :=
  Real.one_le_rpow ((one_le_div v40_scale_positive).mpr hy) (by norm_num)

theorem v40_scale_fifth_upper : v40Scale^(1/5 : ℝ) ≤ (1430302:ℝ)/10^6 := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast v40_scale_positive.le]
  norm_num [v40Scale]

theorem v40_cutoff_two_fifths_power {y : ℝ} (hy : 0 < y) :
    (v40Cutoff y)^(-(2/5 : ℝ)) = v40Scale^(1/5 : ℝ)*y^(-(1/5 : ℝ)) := by
  rw [v40Cutoff,← Real.rpow_mul (div_nonneg hy.le v40_scale_positive.le)]
  norm_num only [show (1/2:ℝ)*(-(2/5))=-(1/5) by norm_num]
  rw [Real.div_rpow hy.le v40_scale_positive.le,
    Real.rpow_neg v40_scale_positive.le,div_inv_eq_mul]
  exact mul_comm _ _

theorem retained_weight_mass : linearWeight (111/100) 1 + weightedErrorMoment (111/100) =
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

theorem two_fifths_coefficient_upper :
    48*twinConstant*(35437122/100000)*Certificate75.abelWeightMass*v40Scale^(1/5:ℝ)
      ≤ (4920007:ℝ)/100 := by
  have hC0 : 0 ≤ twinConstant := by linarith [Certificate89.manuscript_constant_interval.1]
  have hM0 := Certificate75.abel_weight_mass_nonneg
  calc
    _ ≤ 48*(132032366/10^8)*(35437122/100000)*(1527659523/10^9)*(1430302/10^6) := by
      gcongr
      · exact Real.rpow_nonneg v40_scale_positive.le _
      · exact Certificate89.manuscript_constant_interval.2.le
      · exact Certificate75.abel_weight_mass_upper
      · exact v40_scale_fifth_upper
    _ ≤ (4920007:ℝ)/100 := by norm_num

theorem normalized_two_fifths_remainder {y : ℝ} (hy : v40Scale ≤ y) :
    48*twinConstant*|weightedFiveRoughJ (111/100) (v40Cutoff y)-
      weightedSieveMain (111/100) (v40Cutoff y)| ≤
      (4920007/100)*y^(-(1/5 : ℝ)) := by
  have hy0 := v40_scale_positive.trans_le hy
  have hC0 : 0 ≤ 48*twinConstant := by
    have := Certificate89.manuscript_constant_interval.1; positivity
  have he := (actual_weighted_error_minimum (by norm_num : (0:ℝ)<111/100)
    (by norm_num) (v40_cutoff_ge_one hy)).trans (min_le_left _ _)
  have h := mul_le_mul_of_nonneg_left he hC0
  rw [v40_cutoff_two_fifths_power hy0,retained_weight_mass] at h
  have hc := mul_le_mul_of_nonneg_right two_fifths_coefficient_upper
    (Real.rpow_nonneg hy0.le (-(1/5:ℝ)))
  nlinarith only [h,hc]

end TwinBrunSieve.Certificate112Counts
