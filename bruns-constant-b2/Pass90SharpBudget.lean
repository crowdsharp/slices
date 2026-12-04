import Pass67Deficit

namespace TwinBrunSieve.Certificate90Vaaler
open Certificate67
open Set
open Certificate48 Certificate49 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57 Certificate59 Certificate60 Certificate61 Certificate62 Certificate64 Certificate65 Certificate66

theorem sharp_saved_mass {l b c d : ℝ} (hl : 0 < l) (hb : 1-Real.sin (2*Real.pi*l)/(2*Real.pi*l) ≤ b)
    (hc : |Real.cos (Real.pi*l)| ≤ c)
    (hd : d ≤ savedMass (2*Real.pi*l) (1/2)) (hd0 : 0 ≤ d)
    (hbudget : 0.01027+0.05067*b+0.04734*c-(0.02745+0.0161*d)*l < 0*l^2) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  have hk := kernel_defect_saved hl
  have hm := mixed_phase hl
  have ht := triangleEnergy_exact hl.ne'
  have hpi3 : Real.pi^3 ≤ (3.1416:ℝ)^3 := by gcongr; exact Real.pi_lt_d4.le
  have hrec : (0.0161:ℝ) ≤ 1/(2*Real.pi^3) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hpi3]
  have hsave := mul_le_mul hd hrec (by norm_num) (hd0.trans hd)
  have hcoeff : (2*Real.pi^2/3-2-savedMass (2*Real.pi*l) (1/2))/(2*Real.pi^3)-1/Real.pi^2 ≤
      -(0.02745+0.0161*d) := by
    rw [sub_div]
    rw [mul_one_div] at hsave
    linarith only [first_coeff_refined,hsave]
  have ha := div_le_div_of_nonneg_right hcoeff hl.le
  have pi_low : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have pi_high := Real.pi_lt_d4.le
  have hp : 0 < 2*Real.pi*l := by positivity
  have hb0 : 0 ≤ b := by linarith [(abs_le.mp (sine_quotient_abs_le_one hp.ne')).2]
  have hc0 := (abs_nonneg _).trans hc
  have triangle : 1/(2*Real.pi^2) ≤ (0.05067 : ℝ) := by
    calc
      _ ≤ 1/(2*(3.14159 : ℝ)^2) := by gcongr
      _ ≤ _ := by norm_num
  have kernel : 1/Real.pi^4 ≤ (0.01027 : ℝ) := by
    calc
      _ ≤ 1/(3.14159 : ℝ)^4 := by gcongr
      _ ≤ _ := by norm_num
  have mass : curvatureMass/(2*Real.pi^3) ≤ (0.04734 : ℝ) := by
    rw [curvatureMass_exact]
    have hu : Real.pi^2 ≤ (3.1416 : ℝ)^2 := by gcongr
    calc
      _ ≤ ((3.1416 : ℝ)^2/2-2)/(2*(3.14159 : ℝ)^3) := by gcongr
      _ ≤ _ := by norm_num
  have hq := mul_le_mul hb triangle (by positivity) hb0
  have hmc := mul_le_mul hc mass (div_nonneg curvatureMass_nonneg (by positivity)) hc0
  have hsecond := div_le_div_of_nonneg_right (add_le_add (add_le_add kernel hq) hmc) (sq_nonneg l)
  have hcorr := (div_lt_iff₀ (sq_pos_of_pos hl)).mpr hbudget
  rw [show (0.01027+0.05067*b+0.04734*c-(0.02745+0.0161*d)*l)/l^2 =
      -(0.02745+0.0161*d)/l+(0.01027+0.05067*b+0.04734*c)/l^2 by field_simp; ring] at hcorr
  rw [centeredEnergy_eq_parts hl.le]
  ring_nf at hk hm ht ha hsecond hcorr ⊢
  linarith only [hk,hm,ht,ha,hsecond,hcorr]

theorem sharp_energy_row {l L b c d : ℝ} (hL : 0 < L) (hl : L ≤ l)
    (hb : 1-Real.sin (2*Real.pi*l)/(2*Real.pi*l) ≤ b)
    (hc : |Real.cos (Real.pi*l)| ≤ c)
    (hd : d ≤ savedMass (2*Real.pi*l) (1/2)) (hd0 : 0 ≤ d)
    (h : 0.01027+0.05067*b+0.04734*c-(0.02745+0.0161*d)*L < 0*L^2) :
    centeredEnergy l < l+vaalerEnergyConstant := by
  apply sharp_saved_mass (hL.trans_le hl) hb hc hd hd0
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 0.02745+0.0161*d by positivity)
  have h2 := pow_le_pow_left₀ hL.le hl 2
  linarith only [h,h1,h2]

end TwinBrunSieve.Certificate90Vaaler
