import Pass75Moment
import Pass73Constant
import TwinBrunSieve.SieveScaleCore
import TwinBrunSieve.ConvolutionRemainder

namespace TwinBrunSieve.Certificate75

noncomputable def a8 : ℝ :=
  (4/(kernelMoment 0/2))*((10503/10000)*kernelAbsoluteMass (2/5))*
    abelWeightMass*siftingScale^(1/5:ℝ)

theorem scale_fifth_upper : siftingScale^(1/5:ℝ) ≤ (1430302:ℝ)/10^6 := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast (show 0 ≤ siftingScale by norm_num [siftingScale])]
  norm_num [siftingScale]

theorem a8_of_mass {h : ℝ} (hm : kernelAbsoluteMass (2/5) ≤ h) :
    a8 ≤ (14544184:ℝ)/10^5*h := by
  have h0 := (kernelAbsoluteMass_nonneg (2/5)).trans hm
  have ha : 4/(kernelMoment 0/2) ≤ 4/((631158373:ℝ)/10^10) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Certificate73.leading_lower
  have he := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 10503/10000)
  have he0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 10503/10000) (kernelAbsoluteMass_nonneg (2/5))
  have hp := mul_le_mul ha he he0 (by norm_num)
  have hq := mul_le_mul hp abel_weight_mass_upper abel_weight_mass_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h0))
  have hr := mul_le_mul hq scale_fifth_upper
    (Real.rpow_nonneg (show 0 ≤ siftingScale by norm_num [siftingScale]) _)
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h0)) (by norm_num))
  unfold a8
  exact hr.trans (by linarith only [h0])

end TwinBrunSieve.Certificate75
