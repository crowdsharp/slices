import Oppermann.BackupWindowExact

/-! Exact real-power certificates and uniform cutoffs for backup window. -/
namespace Oppermann.BackupWindow
set_option exponentiation.threshold 5000

theorem base_pos : 0 < N₀ := by norm_num [N₀]
theorem base_real_gt_one : (1 : ℝ) < N₀ := by norm_num [N₀]
theorem sqrt_floor_real : (3*10^16 : ℝ) < Real.sqrt N₀ := by
  apply Real.lt_sqrt_of_sq_lt
  exact_mod_cast sqrt_floor_certificate

theorem z_floor_real : (7118105/1000 : ℝ) < (N₀ : ℝ)^(5/43 : ℝ) := by
  exact rpow_lower_of_integer_certificate base_pos (by norm_num) (by norm_num) z_floor_certificate

theorem y_power_real : (N₀ : ℝ)^(-(57/314 : ℝ)) < (968043394/10^15 : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using negative_rpow_upper_of_integer_certificate
    base_pos (by norm_num) (by norm_num) (by norm_num) y_power_certificate

theorem remainder_power_real : (N₀ : ℝ)^(-(79/860 : ℝ)) < (904965725/10^12 : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using negative_rpow_upper_of_integer_certificate
    base_pos (by norm_num) (by norm_num) (by norm_num) remainder_power_certificate

theorem alpha_power_real : (N₀ : ℝ)^(-(13/200 : ℝ)) < (7023091151/10^12 : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using negative_rpow_upper_of_integer_certificate
    base_pos (by norm_num) (by norm_num) (by norm_num) alpha_power_certificate

theorem inverse_sqrt_real : 1/Real.sqrt (2*(N₀ : ℝ)^(351/860 : ℝ)) < (1/10^6 : ℝ) := by
  have hr := rpow_lower_of_integer_certificate base_pos (by norm_num : 0 < (2 : ℕ)) (by norm_num) inverse_sqrt_certificate
  have hsq : (10^6 : ℝ) < Real.sqrt (2*(N₀ : ℝ)^(351/860 : ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num at hr ⊢
    linarith
  exact one_div_lt_one_div_of_lt (by norm_num) hsq

theorem effective_cutoff_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (7118105/1000 : ℝ) < min (X^(1/2-(13/200 : ℝ)-1/(157/50 : ℝ))) (X^(1/(43/5 : ℝ))) ∧
    (7080 : ℝ) < min (X^(1/2-(13/200 : ℝ)-1/(157/50 : ℝ))) (X^(1/(43/5 : ℝ))) := by
  have hz := z_floor_real.trans_le (Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ N₀) hX (by norm_num))
  have hd := Real.rpow_le_rpow_of_exponent_le (base_real_gt_one.trans_le hX).le
    (by norm_num : (5/43 : ℝ) ≤ 1/2-(13/200 : ℝ)-1/(157/50 : ℝ))
  have hmin := lt_min (hz.trans_le hd) hz
  have hmin' : (7118105/1000 : ℝ) < min (X^(1/2-(13/200 : ℝ)-1/(157/50 : ℝ))) (X^(1/(43/5 : ℝ))) := by
    convert hmin using 1 <;> norm_num
  exact ⟨hmin', lt_trans (by norm_num : (7080 : ℝ) < 7118105/1000) hmin'⟩

theorem lower_level_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (X^(1/(43/5 : ℝ)))^2 ≤ X^(351/860 : ℝ) ∧
    Real.log (X^(351/860 : ℝ))/Real.log (X^(1/(43/5 : ℝ))) = (351/100 : ℝ) := by
  have hX1 := base_real_gt_one.trans_le hX
  have hlevel := rpow_level_ge_square (s := (351/100 : ℝ)) hX1 (by norm_num : (0 : ℝ) < 43/5) (by norm_num)
  have hratio := rpow_level_ratio (s := (351/100 : ℝ)) hX1 (by norm_num : (0 : ℝ) < 43/5)
  norm_num at hlevel hratio ⊢
  exact ⟨hlevel, hratio⟩

theorem rho_real_bound : (1 : ℝ) ≤ 1+2/Real.sqrt N₀ ∧ 1+2/Real.sqrt N₀ < 1+7/10^17 := by
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) sqrt_floor_real
    norm_num at h ⊢
    linarith

theorem rho_power_real_bound {θ : ℝ} (hθ1 : θ ≤ 1) :
    (1+2/Real.sqrt N₀)^θ < (1+7/10^17 : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_le rho_real_bound.1 hθ1
  rw [Real.rpow_one] at h
  exact h.trans_lt rho_real_bound.2

theorem scaled_sieveH_ka :
    Real.exp 2*sieveH ((43/5 : ℝ)*(1/2-1/(157/50 : ℝ)-13/200)) = 1 := by
  have hka : (43/5 : ℝ)*(1/2-1/(157/50 : ℝ)-13/200) = 157337/157000 := by norm_num
  rw [hka, sieveH, if_neg (by norm_num : ¬ (157337/157000 : ℝ) ≤ 1), if_pos (by norm_num)]
  rw [← Real.exp_add]
  norm_num

theorem log_rho_base_bound : Real.log ((1+2/Real.sqrt N₀)*(N₀ : ℝ)) < Real.log (N₀ : ℝ)+7/10^17 := by
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast base_pos
  have hrpos : (0 : ℝ) < 1+2/Real.sqrt N₀ := by positivity
  rw [Real.log_mul hrpos.ne' hNpos.ne']
  have hlog := Real.log_le_sub_one_of_pos hrpos
  have hr := rho_real_bound.2
  linarith

theorem relative_cardinality_bound {N H : ℝ} (hN : (N₀ : ℝ) ≤ N) (hH : Real.sqrt N-1 ≤ H) :
    Real.sqrt N*(1-4/10^17 : ℝ) < H := by
  have hs := sqrt_floor_real.trans_le (Real.sqrt_le_sqrt hN)
  nlinarith

def correctedSquareHi : ℚ := (lam/3)*
  (222/100*k1/(zLo-1)/(1-1/((zLo-1)*logZLo)) + k2*rhoHi*yPowerHi*(1+3*k2/(2*logNLo)))
theorem corrected_square_loss_bound : correctedSquareHi < (0.000770 : ℚ) := by
  norm_num [correctedSquareHi, lam, k1, k2, zLo, logZLo, rhoHi, yPowerHi, logNLo]

end Oppermann.BackupWindow
