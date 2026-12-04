import Pass88Mass
import Pass88Moderate

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76

theorem mass_scaled (N u : ℕ) (h : blockSum massUnits 1 N = u) :
    (u:ℝ)/(10^16) ≤ (fiveRoughJ N : ℝ) ∧ (fiveRoughJ N : ℝ) ≤ ((u:ℝ)+N)/(10^16) := by
  obtain ⟨hl,hh⟩ := mass_enclosure N h
  change (u:ℚ) ≤ (10^16)*fiveRoughJ N at hl
  change (10^16:ℚ)*fiveRoughJ N ≤ (u:ℚ)+N at hh
  constructor
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^16)).2
    rw [mul_comm]
    exact_mod_cast hl
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<10^16)).2
    rw [mul_comm]
    exact_mod_cast hh

theorem polynomial_enclosure {N l h : ℝ} (hl0 : 0 ≤ l) (hN : l ≤ Real.log N) (hh : Real.log N ≤ h) :
    (631158373/10^10)*l^2+(51637840299/10^11)*l+52946869381/10^11 ≤ actualSievePolynomialAt N ∧
    actualSievePolynomialAt N ≤ (63115858372/10^12)*h^2+(51637866178/10^11)*h+52952678438/10^11 := by
  rw [actualSievePolynomialAt_coefficients]
  have h0 := hl0.trans hN
  have hlo := mul_le_mul Certificate73.leading_lower (pow_le_pow_left₀ hl0 hN 2)
    (sq_nonneg _) laurent_leading_coefficient_pos.le
  have hhi := mul_le_mul Certificate73.leading_upper (pow_le_pow_left₀ h0 hh 2)
    (sq_nonneg _) (by norm_num)
  obtain ⟨al,ah⟩ := Certificate74.linear_coefficient_enclosure
  obtain ⟨cl,ch⟩ := Certificate74.constant_coefficient_enclosure
  constructor
  · exact add_le_add (add_le_add hlo (mul_le_mul al hN hl0 (le_trans (by norm_num) al))) cl
  · exact add_le_add (add_le_add hhi (mul_le_mul ah hh h0 (by norm_num))) ch
end TwinBrunSieve.Certificate88
