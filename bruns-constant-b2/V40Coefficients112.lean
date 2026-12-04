import QuarterNumerics111
import Pass90LaurentFinal
import Pass74Denominator
import TwinBrunSieve.RationalLogCertificates

namespace TwinBrunSieve.Certificate112V40
open Certificate72 Certificate73 Certificate74 Certificate76
open Certificate111Quarter
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem v40_constant_ratio_lower :
    (8389113 : ℝ)/10^6 ≤ actualSieveA0/actualSieveA2 := by
  have ha := Certificate73.leading_upper
  have hc := Certificate90Curve.manuscript_constant_coefficient.1
  have hm := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 8389113/10^6)
  apply (le_div_iff₀ laurent_leading_coefficient_pos).2
  exact hm.trans ((by norm_num :
    (8389113 : ℝ)/10^6*(63115858372/10^12) ≤ 52948607/10^8).trans hc)

theorem v40_scale_sqrt_upper : Real.sqrt v40Scale ≤ (2446506 : ℝ)/10^6 := by
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · norm_num [v40Scale]

theorem v40_constant_ratio_upper :
    actualSieveA0/actualSieveA2 ≤ (8389219 : ℝ)/10^6 := by
  have ha := Certificate73.leading_lower
  have hc := Certificate90Curve.manuscript_constant_coefficient.2
  apply (div_le_iff₀ laurent_leading_coefficient_pos).2
  have hm := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 8389219/10^6)
  exact hc.trans ((by norm_num :
    (52949258 : ℝ)/10^8 ≤ (8389219/10^6)*(631158373/10^10)).trans hm)

/-- The endpoint correction at the exact V40 scale is below 91.60. -/
theorem v40_endpoint_coefficient_upper :
    (4/actualSieveA2)*((2*actualSieveA2+actualSieveA0)/(111/100))*
      Real.sqrt v40Scale ≤ (458 : ℝ)/5 := by
  have ha : actualSieveA2 ≠ 0 := laurent_leading_coefficient_pos.ne'
  have he : (4/actualSieveA2)*((2*actualSieveA2+actualSieveA0)/(111/100)) =
      4*(2+actualSieveA0/actualSieveA2)/(111/100) := by
    field_simp [ha]
    <;> ring
  rw [he]
  have h : 4*(2+actualSieveA0/actualSieveA2)/(111/100) ≤
      4*(2+(8389219 : ℝ)/10^6)/(111/100) := by
    linarith only [v40_constant_ratio_upper]
  exact (mul_le_mul h v40_scale_sqrt_upper (Real.sqrt_nonneg _)
    (by norm_num)).trans (by norm_num)

end TwinBrunSieve.Certificate112V40
