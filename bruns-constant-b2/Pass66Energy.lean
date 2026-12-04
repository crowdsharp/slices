import Pass66Budget
import Pass66Trig

namespace TwinBrunSieve.Certificate66
open Set
open Certificate53 Certificate54 Certificate61

theorem energy_from_33_10 {l : ℝ} (hl : 3.3 ≤ l) : centeredEnergy l < l+8988/10000 := by
  have hp : 0 < l := by linarith
  have hc : |Real.cos (Real.pi*l)| ≤ 3.15*|l-3.5| := by
    convert half_phase_linear l 3 using 1 <;> norm_num
  by_cases h1 : l ≤ 3.5
  · rw [abs_of_nonpos (by linarith : l-3.5 ≤ 0)] at hc
    apply energy_budget hp (triangle_budget_rising 3 (by norm_num; linarith) (by norm_num at *; linarith)) hc
    nlinarith [sq_nonneg (l-3.3)]
  by_cases h2 : l ≤ 3.75
  · rw [abs_of_nonneg (by linarith : 0 ≤ l-3.5)] at hc
    apply energy_budget hp (triangle_budget_large hl) hc
    nlinarith [sq_nonneg l]
  by_cases h3 : l ≤ 4
  · have ha : 3.75 ≤ l := by linarith
    apply energy_budget hp (triangle_before_four ha h3) (phase_before_four ha h3)
    have hs : (3.75 : ℝ)^2 ≤ l^2 := by gcongr
    calc
      _ = (1854069/4912840000 : ℝ) - 0.2210778*((4-l)-34135/368463)^2 := by norm_num1; ring
      _ ≤ (1854069/4912840000 : ℝ) := sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))
      _ < 0.000037*(3.75 : ℝ)^2 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  by_cases h4 : l ≤ 4.1
  · apply energy_budget hp (triangle_budget_rising 4 (by norm_num; linarith) (by norm_num; linarith)) (Real.abs_cos_le_one _)
    nlinarith [sq_nonneg l]
  apply energy_budget hp (triangle_budget_large hl) (Real.abs_cos_le_one _)
  nlinarith [sq_nonneg l]

end TwinBrunSieve.Certificate66


