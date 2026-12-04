import Pass66Cancellation

namespace TwinBrunSieve.Certificate66
open Set
open Certificate48 Certificate49 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate59 Certificate60 Certificate61 Certificate62 Certificate64 Certificate65

private theorem pi_low : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
private theorem pi_high : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le

theorem first_coeff_refined :
    (2*Real.pi^2/3-2)/(2*Real.pi^3)-1/Real.pi^2 ≤ -(0.02745 : ℝ) := by
  rw [show (2*Real.pi^2/3-2)/(2*Real.pi^3)-1/Real.pi^2 =
      (2*Real.pi^2-6*Real.pi-6)/(6*Real.pi^3) by field_simp; ring]
  apply (div_le_iff₀ (by positivity : 0 < 6*Real.pi^3)).mpr
  have h2 : Real.pi^2 ≤ (3.1416 : ℝ)^2 := by gcongr; exact pi_high
  have h3 : Real.pi^3 ≤ (3.1416 : ℝ)^3 := by gcongr; exact pi_high
  nlinarith only [pi_low,h2,h3]

/-- Keep the sine quotient from the triangular energy and the half-angle cosine from the mixed energy separate. -/
theorem energy_budget {l b c : ℝ} (hl : 0 < l) (hb : 1-Real.sin (2*Real.pi*l)/(2*Real.pi*l) ≤ b)
    (hc : |Real.cos (Real.pi*l)| ≤ c)
    (hbudget : 0.01027+0.05067*b+0.04734*c-0.02745*l < 0.000037*l^2) :
    centeredEnergy l < l+8988/10000 := by
  have hk := kernel_defect_upper hl
  have hm := mixed_phase hl
  have ht := triangleEnergy_exact hl.ne'
  have ha := div_le_div_of_nonneg_right first_coeff_refined hl.le
  have hp : 0 < 2*Real.pi*l := by positivity
  have hb0 : 0 ≤ b := by linarith [(abs_le.mp (sine_quotient_abs_le_one hp.ne')).2]
  have hc0 := (abs_nonneg _).trans hc
  have triangle : 1/(2*Real.pi^2) ≤ (0.05067 : ℝ) := by
    calc
      _ ≤ 1/(2*(3.14159 : ℝ)^2) := by gcongr; exact pi_low
      _ ≤ _ := by norm_num
  have kernel : 1/Real.pi^4 ≤ (0.01027 : ℝ) := by
    calc
      _ ≤ 1/(3.14159 : ℝ)^4 := by gcongr; exact pi_low
      _ ≤ _ := by norm_num
  have mass : curvatureMass/(2*Real.pi^3) ≤ (0.04734 : ℝ) := by
    rw [curvatureMass_exact]
    have hu : Real.pi^2 ≤ (3.1416 : ℝ)^2 := by gcongr; exact pi_high
    calc
      _ ≤ ((3.1416 : ℝ)^2/2-2)/(2*(3.14159 : ℝ)^3) := by gcongr; linarith [pi_low]
      _ ≤ _ := by norm_num
  have hq := mul_le_mul hb triangle (by positivity) hb0
  have hmc := mul_le_mul hc mass (div_nonneg curvatureMass_nonneg (by positivity)) hc0
  have hsecond := div_le_div_of_nonneg_right (add_le_add (add_le_add kernel hq) hmc) (sq_nonneg l)
  have hcorr := (div_lt_iff₀ (sq_pos_of_pos hl)).mpr hbudget
  rw [show (0.01027+0.05067*b+0.04734*c-0.02745*l)/l^2 =
      -0.02745/l+(0.01027+0.05067*b+0.04734*c)/l^2 by field_simp; ring] at hcorr
  rw [centeredEnergy_eq_parts hl.le]
  ring_nf at hk hm ht ha hsecond hcorr ⊢
  linarith only [hk,hm,ht,ha,hsecond,hcorr,Certificate47.vaalerEnergyConstant_le_0898763]

end TwinBrunSieve.Certificate66
