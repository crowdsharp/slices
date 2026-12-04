import Oppermann.BackupWindowLowerMain

/-! Uniform numerical bounds for the squarefree lower-sieve remainder. -/
namespace Oppermann.BackupWindow

theorem log_rho_base_enclosure :
    Real.log ((1+2/Real.sqrt N₀)*(N₀ : ℝ)) < (logRhoNHi : ℝ) := by
  have h := log_rho_base_bound
  have hn := log_base_enclosure.2
  norm_num [logRhoNHi, logNHi]
  linarith

theorem lower_remainder_power_uniform {N X : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N) :
    X^(351/860 : ℝ)*Real.log X/Real.sqrt N <
      (rhoHi : ℝ)*(dPowerHi : ℝ)*(logRhoNHi : ℝ) := by
  have hn := log_base_enclosure.1
  have hth : 1 < (1/2-(351/860 : ℝ))*Real.log (N₀ : ℝ) := by linarith
  have h := normalized_remainder_log_bound (η := (351/860 : ℝ)) base_real_gt_one.le
    hN hXlo hXhi (by norm_num) (by norm_num) hth
  have hr := rho_power_real_bound (by norm_num : (351/860 : ℝ) ≤ 1)
  have hp := remainder_power_real
  have hl := log_rho_base_enclosure
  have hρpos : (0 : ℝ) < 1+2/Real.sqrt N₀ := by positivity
  have hp0 : 0 ≤ (N₀ : ℝ)^(-(79/860 : ℝ)) := by positivity
  have hr0 : (0 : ℝ) ≤ rhoHi := by norm_num [rhoHi]
  have hd0 : (0 : ℝ) < dPowerHi := by norm_num [dPowerHi]
  have hlog0 : 0 ≤ Real.log ((1+2/Real.sqrt N₀)*(N₀ : ℝ)) := by
    apply Real.log_nonneg
    have h1 := rho_real_bound.1
    have h2 := base_real_gt_one
    nlinarith
  have hr' : (1+2/Real.sqrt N₀)^(351/860 : ℝ) ≤ (rhoHi : ℝ) := by simpa [rhoHi] using hr.le
  have hp' : (N₀ : ℝ)^(-(79/860 : ℝ)) ≤ (dPowerHi : ℝ) := by simpa [dPowerHi] using hp.le
  have hprod := mul_le_mul hr' hp' hp0 hr0
  have htotal := (mul_le_mul_of_nonneg_right hprod hlog0).trans_lt
    (mul_lt_mul_of_pos_left hl (mul_pos (by norm_num [rhoHi] : (0 : ℝ) < rhoHi) hd0))
  norm_num at h
  exact h.trans_lt htotal

theorem inverse_sqrt_level_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    1/Real.sqrt (2*X^(351/860 : ℝ)) < (1/10^6 : ℝ) := by
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ N₀) hX (by norm_num : (0 : ℝ) ≤ 351/860)
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2))
  have hpos : 0 < Real.sqrt (2*(N₀ : ℝ)^(351/860 : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have hN : (0 : ℝ) < N₀ := by exact_mod_cast base_pos
    positivity
  exact (one_div_le_one_div_of_le hpos hs).trans_lt inverse_sqrt_real

theorem squarefree_remainder_factorization {D : ℝ} (hD : 0 < D) :
    6/Real.pi^2*(2*D)+(1/2)*Real.sqrt (2*D) = (12/Real.pi^2+1/Real.sqrt (2*D))*D := by
  have hs : 0 < Real.sqrt (2*D) := Real.sqrt_pos.mpr (by positivity)
  have he := Real.sq_sqrt (by positivity : 0 ≤ 2*D)
  have hroot : (1/2)*Real.sqrt (2*D) = D/Real.sqrt (2*D) := by
    apply (eq_div_iff hs.ne').mpr
    nlinarith
  rw [hroot]
  ring

theorem squarefree_remainder_density_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    6/Real.pi^2*(2*X^(351/860 : ℝ))+(1/2)*Real.sqrt (2*X^(351/860 : ℝ)) <
      (1215855/10^6+1/10^6 : ℝ)*X^(351/860 : ℝ) := by
  have hXpos : 0 < X := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hX
  have hD := Real.rpow_pos_of_pos hXpos (351/860 : ℝ)
  rw [squarefree_remainder_factorization hD]
  exact mul_lt_mul_of_pos_right (add_lt_add squarefree_density_enclosure.2
    (inverse_sqrt_level_uniform hX)) hD

theorem squarefree_remainder_numeric {N X : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N) :
    (43/150 : ℝ)*(6/Real.pi^2*(2*X^(351/860 : ℝ))+(1/2)*Real.sqrt (2*X^(351/860 : ℝ))) <
      (0.02406207 : ℝ)*Real.sqrt N/Real.log X := by
  have hX := hN.trans hXlo.le
  have hlog := Real.log_pos (base_real_gt_one.trans_le hX)
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hs := Real.sqrt_pos.mpr hNpos
  have hd := squarefree_remainder_density_uniform hX
  have hp := lower_remainder_power_uniform hN hXlo hXhi
  have hc : (lowerRemainderHi : ℝ) < (0.02406207 : ℝ) := by
    have h : (lowerRemainderHi : ℝ) < ((0.02406207 : ℚ) : ℝ) := Rat.cast_lt.mpr (by convert lower_remainder_bound using 1 <;> norm_num)
    norm_num at h ⊢
    exact h
  have hnorm := mul_lt_mul_of_pos_right hd (div_pos hlog hs)
  have hpow := mul_lt_mul_of_pos_left hp (by norm_num : (0 : ℝ) < 1215855/10^6+1/10^6)
  have hcoef : (43/150 : ℝ)*(1215855/10^6+1/10^6)*(rhoHi : ℝ)*(dPowerHi : ℝ)*(logRhoNHi : ℝ) < 0.02406207 := by
    norm_num [lowerRemainderHi, lam, k2] at hc ⊢
    exact hc
  apply (lt_div_iff₀ hlog).mpr
  have hscaled := mul_lt_mul_of_pos_right
    ((mul_lt_mul_of_pos_left (hnorm.trans (by convert hpow using 1 <;> ring))
      (by norm_num : (0 : ℝ) < 43/150)).trans (by convert hcoef using 1 <;> ring)) hs
  convert hscaled using 1 <;> field_simp <;> ring

end Oppermann.BackupWindow
