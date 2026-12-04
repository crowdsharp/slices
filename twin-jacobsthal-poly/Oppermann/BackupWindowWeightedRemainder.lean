import Oppermann.BackupWindowUpperConstants

/-! Uniform numerical bound for the weighted remainder in backup window. -/
namespace Oppermann.BackupWindow

theorem weighted_remainder_power_uniform {N X : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N) :
    X^(87/200 : ℝ)*Real.log X/Real.sqrt N <
      (rhoHi : ℝ)*(alphaPowerHi : ℝ)*(logRhoNHi : ℝ) := by
  have hn := log_base_enclosure.1
  have hth : 1 < (1/2-(87/200 : ℝ))*Real.log (N₀ : ℝ) := by linarith
  have h := normalized_remainder_log_bound (η := (87/200 : ℝ)) base_real_gt_one.le
    hN hXlo hXhi (by norm_num) (by norm_num) hth
  have hr := rho_power_real_bound (by norm_num : (87/200 : ℝ) ≤ 1)
  have hp := alpha_power_real
  have hl := log_rho_base_enclosure
  have hρpos : (0 : ℝ) < 1+2/Real.sqrt N₀ := by positivity
  have hp0 : 0 ≤ (N₀ : ℝ)^(-(13/200 : ℝ)) := by positivity
  have hr0 : (0 : ℝ) ≤ rhoHi := by norm_num [rhoHi]
  have hd0 : (0 : ℝ) < alphaPowerHi := by norm_num [alphaPowerHi]
  have hlog0 : 0 ≤ Real.log ((1+2/Real.sqrt N₀)*(N₀ : ℝ)) := by
    apply Real.log_nonneg
    have h1 := rho_real_bound.1
    have h2 := base_real_gt_one
    nlinarith
  have hr' : (1+2/Real.sqrt N₀)^(87/200 : ℝ) ≤ (rhoHi : ℝ) := by simpa [rhoHi] using hr.le
  have hp' : (N₀ : ℝ)^(-(13/200 : ℝ)) ≤ (alphaPowerHi : ℝ) := by simpa [alphaPowerHi] using hp.le
  have hprod := mul_le_mul hr' hp' hp0 hr0
  have htotal := (mul_le_mul_of_nonneg_right hprod hlog0).trans_lt
    (mul_lt_mul_of_pos_left hl (mul_pos (by norm_num [rhoHi] : (0 : ℝ) < rhoHi) hd0))
  norm_num at h
  exact h.trans_lt htotal


theorem weighted_remainder_numeric {N X : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N) :
    2*X^(1/2-(13/200 : ℝ))*weightedReciprocalBound X (43/5) (157/50)/3 <
      (0.13472701 : ℝ)*Real.sqrt N/Real.log X := by
  have hX := hN.trans hXlo.le
  have hlog := Real.log_pos (base_real_gt_one.trans_le hX)
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hs := Real.sqrt_pos.mpr hNpos
  have hp := weighted_remainder_power_uniform hN hXlo hXhi
  have hw := reciprocal_bound_uniform hX
  have hprod := mul_le_mul hp.le hw.2 hw.1
    (by norm_num [rhoHi, alphaPowerHi, logRhoNHi, logNHi] :
      (0 : ℝ) ≤ (rhoHi : ℝ)*(alphaPowerHi : ℝ)*(logRhoNHi : ℝ))
  have hc : (eHi : ℝ) < ((0.13472701 : ℚ) : ℝ) := Rat.cast_lt.mpr (by convert e_bound using 1 <;> norm_num)
  have hcoef : (2/3 : ℝ)*(rhoHi : ℝ)*(alphaPowerHi : ℝ)*(logRhoNHi : ℝ)*(wHi : ℝ) < 0.13472701 := by
    norm_num [eHi] at hc
    convert hc using 1 <;> push_cast <;> ring
  have hn := (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2/3)).trans_lt
    (by convert hcoef using 1 <;> ring)
  have hf := mul_lt_mul_of_pos_right hn hs
  apply (lt_div_iff₀ hlog).mpr
  convert hf using 1 <;> norm_num <;> field_simp only [hs.ne'] <;> ring

end Oppermann.BackupWindow
