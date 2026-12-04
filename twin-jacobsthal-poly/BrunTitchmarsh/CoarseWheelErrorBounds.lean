import BrunTitchmarsh.WheelCountingLimits
import BrunTitchmarsh.WheelDensityDecimals

/-! Explicit coarse error constants obtained without extending any finite
enumeration. Adding wheel factors only decreases the absolute kernel mass. -/
namespace BrunTitchmarsh
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem convolutionWeight_abs_antitone_dvd {M N : ℕ} (hMN : M ∣ N) (n : ℕ) :
    |convolutionWeight N n| ≤ |convolutionWeight M n| := by
  by_cases hn : n.Coprime N
  · have hm := hn.of_dvd_right hMN
    simp only [convolutionWeight,coprimeRestriction_apply,if_pos hn,if_pos hm,le_refl]
  · rw [convolutionWeight_eq_zero hn,abs_zero]
    exact abs_nonneg _

theorem convolutionHalfMass_antitone_dvd {M N : ℕ} (hMN : M ∣ N) :
    convolutionHalfMass N ≤ convolutionHalfMass M := by
  apply Summable.tsum_le_tsum _ (convolutionWeight_abs_summable N)
    (convolutionWeight_abs_summable M)
  intro n
  exact div_le_div_of_nonneg_right (convolutionWeight_abs_antitone_dvd hMN n)
    (Real.sqrt_nonneg _)

theorem squarefreeDensity_le_one (M : ℕ) : squarefreeDensity M ≤ 1 := by
  have hprod : (∏ p ∈ M.primeFactors, (1+1/(p : ℝ))⁻¹) ≤ 1 := by
    apply prod_le_one
    · intro p _; positivity
    · intro p _
      apply inv_le_one_of_one_le₀
      have : 0 ≤ 1/(p : ℝ) := by positivity
      linarith
  have hpi := Real.pi_gt_d2
  have hratio : (6 : ℝ)/Real.pi^2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith
  unfold squarefreeDensity
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (by simpa using hratio)

theorem convolutionHalfMass_30030_le : convolutionHalfMass 30030 ≤ (175/114 : ℝ) :=
  (convolutionHalfMass_antitone_dvd (by norm_num : 210 ∣ 30030)).trans convolutionHalfMass_210_le

theorem jCountErrorConstant_30030_le : jCountErrorConstant 30030 ≤ 9000 := by
  have ht : (30030 : ℕ).totient = 5760 := by
    have h := mass_30030
    rw [mass_eq_totient] at h
    exact_mod_cast h
  have hm : max ((30030 : ℕ).totient+2*density 30030) (squarefreeDensity 30030) ≤
      (5761 : ℝ) := by
    apply max_le
    · rw [ht,discrepancyTable_30030.1]
      norm_num
    · exact (squarefreeDensity_le_one _).trans (by norm_num)
  have hv0 : 0 ≤ convolutionHalfMass 30030 := by
    unfold convolutionHalfMass
    exact tsum_nonneg (fun _ => by positivity)
  have h := mul_le_mul hm convolutionHalfMass_30030_le hv0 (by norm_num : (0 : ℝ) ≤ 5761)
  unfold jCountErrorConstant
  linarith

theorem upsilonSum_30030_coarse_error {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 30030 W-upsilonDensity 30030*W| ≤ 9000*Real.sqrt W := by
  have h := upsilonSum_error_unconditional (by norm_num : 0 < (30030 : ℕ)) hW
  have hc := mul_le_mul_of_nonneg_right jCountErrorConstant_30030_le (Real.sqrt_nonneg W)
  unfold jCountErrorConstant at hc
  nlinarith [h]

theorem jResidual_30030_coarse_error (n : ℕ) :
    |jResidual 30030 n| ≤ 9000*Real.sqrt n :=
  (jResidual_bound_unconditional (by norm_num) n).trans
    (mul_le_mul_of_nonneg_right jCountErrorConstant_30030_le (Real.sqrt_nonneg _))

theorem jSum_30030_coarse_log_error {W : ℝ} (hW : 4 ≤ W) :
    |jSum 30030 W-density 30030*(Real.log W+selbergEta 30030)| ≤ 36000/Real.sqrt W := by
  have h := jSum_log_error_floor (by norm_num : (0 : ℝ) ≤ 9000)
    (fun n _ => jResidual_30030_coarse_error n) (by linarith : 1 ≤ W)
  rw [jLogConstant_eq_density_eta (by norm_num : 0 < (30030 : ℕ))] at h
  have hn0 : (0 : ℝ) < ⌊W⌋₊ := by
    have h := Nat.lt_floor_add_one W
    linarith
  have hs0 : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by linarith)
  have ht0 : 0 < Real.sqrt ⌊W⌋₊ := Real.sqrt_pos.mpr hn0
  have hr : Real.sqrt W/Real.sqrt ⌊W⌋₊ ≤ (7/6 : ℝ) :=
    (div_le_iff₀ ht0).mpr (sqrt_floor_comparison hW)
  have hr' := sqrt_div_floor_le hW
  have hd := density_le_one 30030
  have hb : 3*9000/Real.sqrt ⌊W⌋₊+density 30030/(⌊W⌋₊ : ℝ) ≤ 36000/Real.sqrt W := by
    apply (le_div_iff₀ hs0).mpr
    calc
      _ = 27000*(Real.sqrt W/Real.sqrt ⌊W⌋₊)+
          density 30030*(Real.sqrt W/(⌊W⌋₊ : ℝ)) := by ring
      _ ≤ 27000*(7/6)+density 30030*(2/3) :=
        add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num))
          (mul_le_mul_of_nonneg_left hr' (density_nonneg _))
      _ ≤ _ := by linarith
  convert h.trans hb using 1
  congr 1
  ring

end BrunTitchmarsh
