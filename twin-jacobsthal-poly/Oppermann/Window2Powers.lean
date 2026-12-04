import Oppermann.Window2Exact

/-! Exact real-power certificates and uniform cutoffs for Window 2. -/
namespace Oppermann.Window2
set_option exponentiation.threshold 5000

theorem base_pos : 0 < N₀ := by norm_num [N₀]
theorem base_real_gt_one : (1 : ℝ) < N₀ := by norm_num [N₀]
theorem sqrt_floor_real : (9*10^20 : ℝ) < Real.sqrt N₀ := by
  apply Real.lt_sqrt_of_sq_lt
  exact_mod_cast sqrt_floor_certificate

theorem z_base_exact : (N₀ : ℝ)^(5/42 : ℝ) = 100000 := by
  have h := rpow_fraction_nat_power (Nat.cast_nonneg N₀) (by norm_num : 0 < (42 : ℕ)) (m := 5)
  have hpow : ((N₀ : ℝ)^(5/42 : ℝ))^42 = (100000 : ℝ)^42 := by
    convert h using 1 <;> norm_num [N₀]
  exact (pow_left_inj₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 100000) (by norm_num : (42 : ℕ) ≠ 0)).mp hpow

theorem y_power_real : (N₀ : ℝ)^(-(11/62 : ℝ)) < (353499/10^13 : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using negative_rpow_upper_of_integer_certificate
    base_pos (by norm_num) (by norm_num) (by norm_num) y_power_certificate

theorem remainder_power_real : (N₀ : ℝ)^(-(13/168 : ℝ)) < (562341326/10^12 : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using negative_rpow_upper_of_integer_certificate
    base_pos (by norm_num) (by norm_num) (by norm_num) remainder_power_certificate

theorem alpha_power_real : (N₀ : ℝ)^(-(57/1000 : ℝ)) < (4036453930/10^12 : ℝ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using negative_rpow_upper_of_integer_certificate
    base_pos (by norm_num) (by norm_num) (by norm_num) alpha_power_certificate

theorem inverse_sqrt_real : 1/Real.sqrt (2*(N₀ : ℝ)^(71/168 : ℝ)) < (1/10^8 : ℝ) := by
  have hr := rpow_lower_of_integer_certificate base_pos (by norm_num : 0 < (2 : ℕ)) (by norm_num) inverse_sqrt_certificate
  have hsq : (10^8 : ℝ) < Real.sqrt (2*(N₀ : ℝ)^(71/168 : ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num at hr ⊢
    linarith
  exact one_div_lt_one_div_of_lt (by norm_num) hsq

theorem effective_cutoff_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (99999 : ℝ) < min (X^(1/2-(57/1000 : ℝ)-1/(31/10 : ℝ))) (X^(1/(42/5 : ℝ))) ∧
    (100000 : ℝ) ≤ min (X^(1/2-(57/1000 : ℝ)-1/(31/10 : ℝ))) (X^(1/(42/5 : ℝ))) := by
  have hz : (100000 : ℝ) ≤ X^(5/42 : ℝ) := by
    rw [← z_base_exact]
    exact Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ N₀) hX (by norm_num)
  have hd := Real.rpow_le_rpow_of_exponent_le (base_real_gt_one.trans_le hX).le
    (by norm_num : (5/42 : ℝ) ≤ 1/2-(57/1000 : ℝ)-1/(31/10 : ℝ))
  have hmin := le_min (hz.trans hd) hz
  have hmin' : (100000 : ℝ) ≤ min (X^(1/2-(57/1000 : ℝ)-1/(31/10 : ℝ))) (X^(1/(42/5 : ℝ))) := by
    convert hmin using 1 <;> norm_num
  exact ⟨lt_of_lt_of_le (by norm_num : (99999 : ℝ) < 100000) hmin', hmin'⟩

theorem lower_level_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (X^(1/(42/5 : ℝ)))^2 ≤ X^(71/168 : ℝ) ∧
    Real.log (X^(71/168 : ℝ))/Real.log (X^(1/(42/5 : ℝ))) = (71/20 : ℝ) := by
  have hX1 := base_real_gt_one.trans_le hX
  have hlevel := rpow_level_ge_square (s := (71/20 : ℝ)) hX1 (by norm_num : (0 : ℝ) < 42/5) (by norm_num)
  have hratio := rpow_level_ratio (s := (71/20 : ℝ)) hX1 (by norm_num : (0 : ℝ) < 42/5)
  norm_num at hlevel hratio ⊢
  exact ⟨hlevel, hratio⟩

theorem rho_real_bound : (1 : ℝ) ≤ 1+2/Real.sqrt N₀ ∧ 1+2/Real.sqrt N₀ < 1+3/10^21 := by
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) sqrt_floor_real
    norm_num at h ⊢
    linarith

theorem rho_power_real_bound {θ : ℝ} (hθ1 : θ ≤ 1) :
    (1+2/Real.sqrt N₀)^θ < (1+3/10^21 : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_le rho_real_bound.1 hθ1
  rw [Real.rpow_one] at h
  exact h.trans_lt rho_real_bound.2

theorem scaled_sieveH_ka :
    Real.exp 2*sieveH ((42/5 : ℝ)*(1/2-1/(31/10 : ℝ)-57/1000)) = 1 := by
  have hka : (42/5 : ℝ)*(1/2-1/(31/10 : ℝ)-57/1000) = 78393/77500 := by norm_num
  rw [hka, sieveH, if_neg (by norm_num : ¬ (78393/77500 : ℝ) ≤ 1), if_pos (by norm_num)]
  rw [← Real.exp_add]
  norm_num

theorem log_rho_base_bound : Real.log ((1+2/Real.sqrt N₀)*(N₀ : ℝ)) < Real.log (N₀ : ℝ)+3/10^21 := by
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast base_pos
  have hrpos : (0 : ℝ) < 1+2/Real.sqrt N₀ := by positivity
  rw [Real.log_mul hrpos.ne' hNpos.ne']
  have hlog := Real.log_le_sub_one_of_pos hrpos
  have hr := rho_real_bound.2
  linarith

theorem relative_cardinality_bound {N H : ℝ} (hN : (N₀ : ℝ) ≤ N) (hH : Real.sqrt N-1 ≤ H) :
    Real.sqrt N*(1-2/10^21 : ℝ) < H := by
  have hs := sqrt_floor_real.trans_le (Real.sqrt_le_sqrt hN)
  nlinarith

def correctedSquareHi : ℚ := (lam/3)*
  (222/100*k1/(zLo-1)/(1-1/((zLo-1)*logZLo)) + k2*rhoHi*yPowerHi*(1+3*k2/(2*logNLo)))
theorem corrected_square_loss_bound : correctedSquareHi < (0.000056 : ℚ) := by
  norm_num [correctedSquareHi, lam, k1, k2, zLo, logZLo, rhoHi, yPowerHi, logNLo]

end Oppermann.Window2
