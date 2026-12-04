import TwinJacobsthal.GSecondLogNumerics
import TwinJacobsthal.T6ConstantNumerics
import TwinJacobsthal.GLogCoefficientNumerics

namespace TwinJacobsthal
noncomputable section

/-- Strengthened interval for the integral- and moment-defined G2 constant term. -/
theorem gContourConstantCoefficient_enclosure :
    (48120/100000:ℝ)≤gContourConstantCoefficient ∧
      gContourConstantCoefficient≤(56956/100000:ℝ) := by
  have hT := T6EulerConstant_enclosure
  have hG := sixWheelEulerConstant_enclosure_pass34
  have hS := gPrimeLogSum_enclosure
  have hU := gPrimeSecondLogSum_enclosure
  have hS0 : 0≤gPrimeLogSum := gPrimeLogSum_nonneg
  have hG0 : 0≤sixWheelEulerConstant := sixWheelEulerConstant_pos.le
  have hsl := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤45132095/100000000) hS.1 2
  have hsu := pow_le_pow_left₀ hS0 hS.2 2
  have hpl : (60655630/100000000:ℝ)*(45132095/100000000)≤
      sixWheelEulerConstant*gPrimeLogSum :=
    mul_le_mul hG.1 hS.1 (by norm_num) hG0
  have hpu : sixWheelEulerConstant*gPrimeLogSum≤
      (60655647/100000000:ℝ)*(45201667/100000000) :=
    mul_le_mul hG.2 hS.2 hS0 (by norm_num)
  rw [gContourConstantCoefficient_prime_sums]
  constructor
  · calc
      _ ≤ (6311570/100000000:ℝ)*(18*(4737/10000)+
          12*(60655630/100000000)*(45132095/100000000)+
          (45132095/100000000)^2-43911/10000) := by norm_num
      _ ≤ gContourLeadingCoefficient*(18*(4737/10000)+
          12*(60655630/100000000)*(45132095/100000000)+
          (45132095/100000000)^2-43911/10000) :=
        mul_le_mul_of_nonneg_right gContourLeadingCoefficient_enclosure.1 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) gContourLeadingCoefficient_pos.le
  · calc
      _ ≤ gContourLeadingCoefficient*(18*(5416/10000)+
          12*(60655647/100000000)*(45201667/100000000)+
          (45201667/100000000)^2-42194/10000) :=
        mul_le_mul_of_nonneg_left (by nlinarith) gContourLeadingCoefficient_pos.le
      _ ≤ (6311729/100000000:ℝ)*(18*(5416/10000)+
          12*(60655647/100000000)*(45201667/100000000)+
          (45201667/100000000)^2-42194/10000) :=
        mul_le_mul_of_nonneg_right gContourLeadingCoefficient_enclosure.2 (by norm_num)
      _ ≤ _ := by norm_num

/-- The C2^(0) interval in Lemma 3.2(2), without external numerical assumptions. -/
theorem gContourConstantCoefficient_paper_enclosure :
    (478201/1000000:ℝ)≤gContourConstantCoefficient ∧
      gContourConstantCoefficient≤(579020/1000000:ℝ) := by
  have h := gContourConstantCoefficient_enclosure
  constructor <;> linarith

/-- All three manuscript coefficient intervals now hold for the same G2 polynomial. -/
theorem G2_paper_coefficient_intervals :
    ((6311565/100000000:ℝ)≤gContourLeadingCoefficient ∧
      gContourLeadingCoefficient≤(6311776/100000000:ℝ)) ∧
    ((51636850/100000000:ℝ)≤gContourLogCoefficient ∧
      gContourLogCoefficient≤(51648088/100000000:ℝ)) ∧
    ((478201/1000000:ℝ)≤gContourConstantCoefficient ∧
      gContourConstantCoefficient≤(579020/1000000:ℝ)) :=
  ⟨gContourLeadingCoefficient_paper_enclosure,gContourLogCoefficient_paper_enclosure,
    gContourConstantCoefficient_paper_enclosure⟩

end
end TwinJacobsthal
