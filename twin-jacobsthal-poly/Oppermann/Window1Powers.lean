import Oppermann.PowerCertificates
import Oppermann.SieveDomain
import Oppermann.SieveCutoff

/-! The seven integer certificates from Window 1, translated into actual real
powers and propagated to the whole range X>=N0. -/
namespace Oppermann.Window1

set_option exponentiation.threshold 5000

theorem base_pos : 0 < N₀ := by norm_num [N₀]
theorem base_real_gt_one : (1 : ℝ) < N₀ := by norm_num [N₀]

theorem sqrt_floor_real : (5*10^16 : ℝ) < Real.sqrt N₀ := by
  apply Real.lt_sqrt_of_sq_lt
  exact_mod_cast sqrt_floor_certificate

theorem z_floor_real : (7098501/1000 : ℝ) < (N₀ : ℝ)^(10/87 : ℝ) := by
  have hc : (7098501 : ℕ)^87 < 1000^87*N₀^10 := by
    change (7098501 : ℕ)^87 < (10^3)^87*N₀^10
    simpa only [← pow_mul] using z_floor_certificate
  exact rpow_lower_of_integer_certificate base_pos (by norm_num) (by norm_num) hc

theorem y_power_real : (N₀ : ℝ)^(-(7/39 : ℝ)) < (969/10^9 : ℝ) := by
  have hc : (10^9 : ℕ)^39 < 969^39*N₀^7 := by
    simpa only [← pow_mul] using y_power_certificate
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    negative_rpow_upper_of_integer_certificate base_pos (by norm_num) (by norm_num) (by norm_num) hc

theorem remainder_power_real : (N₀ : ℝ)^(-(13/145 : ℝ)) < (991038/10^9 : ℝ) := by
  have hc : (10^9 : ℕ)^145 < 991038^145*N₀^13 := by
    simpa only [← pow_mul] using remainder_power_certificate
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    negative_rpow_upper_of_integer_certificate base_pos (by norm_num) (by norm_num) (by norm_num) hc

theorem alpha_power_real : (N₀ : ℝ)^(-(8/125 : ℝ)) < (7172498/10^9 : ℝ) := by
  have hc : (10^9 : ℕ)^125 < 7172498^125*N₀^8 := by
    simpa only [← pow_mul] using alpha_power_certificate
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    negative_rpow_upper_of_integer_certificate base_pos (by norm_num) (by norm_num) (by norm_num) hc

theorem inverse_sqrt_real :
    1/Real.sqrt (2*(N₀ : ℝ)^(119/290 : ℝ)) < (1/10^7 : ℝ) := by
  have hc : (10^14 : ℕ)^290 < 2^290*N₀^119 := by
    simpa only [← pow_mul] using inverse_sqrt_certificate
  have hr := rpow_lower_of_integer_certificate base_pos (by norm_num : 0 < (2 : ℕ)) (by norm_num) hc
  have hsq : (10^7 : ℝ) < Real.sqrt (2*(N₀ : ℝ)^(119/290 : ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num at hr ⊢
    linarith
  exact one_div_lt_one_div_of_lt (by norm_num) hsq

theorem dy_gt_z_real : (N₀ : ℝ)^(10/87 : ℝ) < (N₀ : ℝ)^(563/4875 : ℝ) := by
  exact Real.rpow_lt_rpow_of_exponent_lt base_real_gt_one (by norm_num)

/-- Both branches of the effective cutoff exceed the published 7080 threshold. -/
theorem effective_cutoff_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (7098501/1000 : ℝ) <
      min (X ^ (1/2-(8/125 : ℝ)-1/(78/25 : ℝ))) (X ^ (1/(87/10 : ℝ))) ∧
    (7080 : ℝ) <
      min (X ^ (1/2-(8/125 : ℝ)-1/(78/25 : ℝ))) (X ^ (1/(87/10 : ℝ))) := by
  have hX1 := base_real_gt_one.trans_le hX
  have hz := z_floor_real.trans_le (Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ N₀) hX (by norm_num))
  have hdz : X ^ (10/87 : ℝ) ≤ X ^ (563/4875 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
  have hmin : (7098501/1000 : ℝ) < min (X ^ (563/4875 : ℝ)) (X ^ (10/87 : ℝ)) :=
    lt_min (hz.trans_le hdz) hz
  rw [show (1/2-(8/125 : ℝ)-1/(78/25 : ℝ)) = 563/4875 by norm_num,
    show (1/(87/10 : ℝ)) = 10/87 by norm_num]
  exact ⟨hmin, lt_trans (by norm_num : (7080 : ℝ) < 7098501/1000) hmin⟩

theorem lower_level_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (X ^ (1/(87/10 : ℝ)))^2 ≤ X ^ (119/290 : ℝ) ∧
    Real.log (X ^ (119/290 : ℝ))/Real.log (X ^ (1/(87/10 : ℝ))) = (357/100 : ℝ) := by
  have hX1 := base_real_gt_one.trans_le hX
  have hlevel := rpow_level_ge_square (s := (357/100 : ℝ)) hX1 (by norm_num : (0 : ℝ) < 87/10) (by norm_num)
  have hratio := rpow_level_ratio (s := (357/100 : ℝ)) hX1 (by norm_num : (0 : ℝ) < 87/10)
  norm_num at hlevel hratio ⊢
  exact ⟨hlevel, hratio⟩

theorem rho_real_bound :
    (1 : ℝ) ≤ 1+2/Real.sqrt N₀ ∧ 1+2/Real.sqrt N₀ < 1+4/10^17 := by
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) sqrt_floor_real
    norm_num at h ⊢
    linarith

theorem rho_power_real_bound {θ : ℝ} (hθ1 : θ ≤ 1) :
    (1+2/Real.sqrt N₀)^θ < (1+4/10^17 : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_le rho_real_bound.1 hθ1
  rw [Real.rpow_one] at h
  exact h.trans_lt rho_real_bound.2

theorem scaled_sieveH_ka :
    Real.exp 2*sieveH ((87/10 : ℝ)*(1/2-1/(78/25 : ℝ)-8/125)) = 1 := by
  have hka : (87/10 : ℝ)*(1/2-1/(78/25 : ℝ)-8/125) = 16327/16250 := by norm_num
  rw [hka, sieveH, if_neg (by norm_num : ¬ (16327/16250 : ℝ) ≤ 1), if_pos (by norm_num)]
  rw [← Real.exp_add]
  norm_num

theorem log_rho_base_bound :
    Real.log ((1+2/Real.sqrt N₀)*(N₀ : ℝ)) < Real.log (N₀ : ℝ)+4/10^17 := by
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast base_pos
  have hrpos : (0 : ℝ) < 1+2/Real.sqrt N₀ := by positivity
  rw [Real.log_mul hrpos.ne' hNpos.ne']
  have hlog := Real.log_le_sub_one_of_pos hrpos
  have hr := rho_real_bound.2
  linarith

theorem relative_cardinality_bound {N H : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hH : Real.sqrt N-1 ≤ H) :
    Real.sqrt N*(1-2/10^17 : ℝ) < H := by
  have hs := sqrt_floor_real.trans_le (Real.sqrt_le_sqrt hN)
  nlinarith

/-- The cited prime-square lemma requires a one-unit endpoint correction. -/
def correctedSquareHi : ℚ := (lam/3)*
  (222/100*k1/(zLo-1)/(1-1/((zLo-1)*logZLo)) +
    k2*rhoHi*yPowerHi*(1+3*k2/(2*logNLo)))

theorem corrected_square_loss_bound : correctedSquareHi < (0.00080000 : ℚ) := by
  norm_num [correctedSquareHi, lam, k1, k2, zLo, logZLo, rhoHi, yPowerHi, logNLo]

theorem corrected_total_rational_margin :
    (1/30 : ℚ) < lowerMainLo-lowerRemainderHi-m1Hi-m2Hi-eHi-correctedSquareHi := by
  have h₁ := lower_main_bound
  have h₂ := lower_remainder_bound
  have h₃ := m1_bound
  have h₄ := m2_bound
  have h₅ := e_bound
  have h₆ := corrected_square_loss_bound
  linarith

end Oppermann.Window1
