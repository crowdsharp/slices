import Oppermann.BackupWindowConstants
import Oppermann.SharpSieveApplication

/-! The numerical lower-sieve main term in backup window. The only unresolved
constant used here is the explicitly displayed bound on exp(-gamma). -/
namespace Oppermann.BackupWindow

theorem lower_bracket_bound {γ : ℝ} (hγ : Real.exp (-γ) ≤ (gammaExpHi : ℝ)) :
    (fScaledLo : ℝ) <
      (2*Real.log (251/100)-3*Real.exp (-γ)*(113/100000)*116*Real.exp (-151/100))/(351/100) := by
  have hlog := log_s_enclosure.1
  have he := exp_error_enclosure.2
  have hp := mul_le_mul hγ he.le (Real.exp_pos (-151/100)).le
    (by norm_num [gammaExpHi] : (0 : ℝ) ≤ gammaExpHi)
  norm_num [fScaledLo, logSLo, gammaExpHi, eps, exp2SHi, s] at hp ⊢
  nlinarith

theorem lower_bracket_pos {γ : ℝ} (hγ : Real.exp (-γ) ≤ (gammaExpHi : ℝ)) :
    0 < 2*Real.log (251/100)-3*Real.exp (-γ)*(113/100000)*116*Real.exp (-151/100) := by
  have h := lower_bracket_bound hγ
  norm_num [fScaledLo, logSLo, gammaExpHi, eps, exp2SHi, s] at h
  linarith

theorem mertens_lower_factor_bound {l : ℝ} (hl : (logZLo : ℝ) ≤ l) :
    (mertLo : ℝ) ≤ 1-1/(2*l^2) := by
  have h0 : (0 : ℝ) < logZLo := by norm_num [logZLo]
  have hd : 0 < 2*(logZLo : ℝ)^2 := by positivity
  have hp : 2*(logZLo : ℝ)^2 ≤ 2*l^2 := by nlinarith
  have hi := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hd hp
  norm_cast
  dsimp [mertLo]
  push_cast
  linarith

theorem lower_main_coefficient {X γ : ℝ} (hX : (N₀ : ℝ) ≤ X)
    (hγ : Real.exp (-γ) ≤ (gammaExpHi : ℝ)) :
    (lowerMainLo : ℝ) <
      (43/150 : ℝ)*(areaLo : ℝ)*Real.log X*
        lowerSieveKernel γ (113/100000) 116 (X^(1/(43/5 : ℝ))) (X^(351/860 : ℝ)) := by
  have hX1 := base_real_gt_one.trans_le hX
  have hXpos : 0 < X := by linarith
  have hlogX := Real.log_pos hX1
  have hz := log_cutoff_uniform hX
  have hm := mertens_lower_factor_bound (by simpa only [logZLo, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat] using hz.le)
  have hf := lower_bracket_bound hγ
  have hmpos : (0 : ℝ) < mertLo := by norm_num [mertLo, logZLo]
  have hfpos : (0 : ℝ) < fScaledLo := by
    norm_num [fScaledLo, logSLo, gammaExpHi, eps, exp2SHi, s]
  have hFpos := hfpos.trans hf
  have hmul := (mul_lt_mul_of_pos_left hf hmpos).trans_le
    (mul_le_mul_of_nonneg_right hm hFpos.le)
  have hscale : (0 : ℝ) < (43/150)*(areaLo : ℝ)*(43/5) := by norm_num [areaLo]
  have htotal := mul_lt_mul_of_pos_left hmul hscale
  have hratio := (lower_level_uniform hX).2
  have hlogeq : Real.log (X^(1/(43/5 : ℝ))) = (5/43 : ℝ)*Real.log X := by
    rw [Real.log_rpow hXpos]
    norm_num
  unfold lowerSieveKernel
  rw [hratio, hlogeq]
  rw [hlogeq] at htotal
  have hne := hlogX.ne'
  norm_num at htotal ⊢
  convert htotal using 1
  · norm_num [lowerMainLo, lam, k2, k1]
    ring
  · field_simp
    <;> ring


theorem lower_kernel_pos {X γ : ℝ} (hX : (N₀ : ℝ) ≤ X)
    (hγ : Real.exp (-γ) ≤ (gammaExpHi : ℝ)) :
    0 < lowerSieveKernel γ (113/100000) 116 (X^(1/(43/5 : ℝ))) (X^(351/860 : ℝ)) := by
  have h := lower_main_coefficient hX hγ
  have hlo : (0 : ℝ) < lowerMainLo := by
    have hr : (0 : ℚ) < lowerMainLo := lt_trans (by norm_num) lower_main_bound
    exact_mod_cast hr
  have hfactor : (0 : ℝ) < (43/150)*(areaLo : ℝ)*Real.log X := by
    have hlog := Real.log_pos (base_real_gt_one.trans_le hX)
    have harea : (0 : ℝ) < areaLo := by norm_num [areaLo]
    positivity
  exact (mul_pos_iff_of_pos_left hfactor).mp (hlo.trans h)

theorem lower_main_actual {X γ H a : ℝ} (hX : (N₀ : ℝ) ≤ X)
    (hγ : Real.exp (-γ) ≤ (gammaExpHi : ℝ)) (hH : 0 < H)
    (harea : H*(areaLo : ℝ) ≤ a) :
    (1.25051056 : ℝ)*H/Real.log X < (43/150 : ℝ)*a*
      lowerSieveKernel γ (113/100000) 116 (X^(1/(43/5 : ℝ))) (X^(351/860 : ℝ)) := by
  have hlog := Real.log_pos (base_real_gt_one.trans_le hX)
  have hK := lower_kernel_pos hX hγ
  have hc := lower_main_coefficient hX hγ
  have hlo : (1.25051056 : ℝ) < lowerMainLo := by
    have hq : ((1.25051056 : ℚ) : ℝ) < (lowerMainLo : ℝ) := Rat.cast_lt.mpr (by convert lower_main_bound using 1 <;> norm_num)
    norm_num at hq ⊢
    exact hq
  have hh := mul_lt_mul_of_pos_right (hlo.trans hc) hH
  have hs := mul_le_mul_of_nonneg_right harea
    (show 0 ≤ (43/150 : ℝ)*Real.log X*
      lowerSieveKernel γ (113/100000) 116 (X^(1/(43/5 : ℝ))) (X^(351/860 : ℝ)) by positivity)
  apply (div_lt_iff₀ hlog).mpr
  nlinarith

theorem lower_sieve_backup_window_count
    (hsq : SquarefreeCountInput)
    {f C₂ : ℝ → ℝ} {γ X : ℝ}
    (hsieve : PublishedLowerSieveInput f C₂) (hform : LowerClosedFormInput γ f)
    (hmertens : MertensLowerInput γ) (hC : LowerCoefficientInput C₂)
    (hpartial : PartialMertensInput 7080 (113/100000))
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hX : (N₀ : ℝ) ≤ X) (hγ : Real.exp (-γ) ≤ (gammaExpHi : ℝ)) :
    (A.card : ℝ)*lowerSieveKernel γ (113/100000) 116 (X^(1/(43/5 : ℝ))) (X^(351/860 : ℝ)) -
      (6/Real.pi^2*(2*X^(351/860 : ℝ))+(1/2)*Real.sqrt (2*X^(351/860 : ℝ))) <
        (siftedSet A (X^(1/(43/5 : ℝ)))).card := by
  have hz := (effective_cutoff_uniform hX).2.trans_le (min_le_right _ _)
  have hD := (lower_level_uniform hX).1
  have hs := (lower_level_uniform hX).2
  have hadm := admissible_two_of_partial_mertens hpartial (by norm_num) (by norm_num) hz.le
  have hb := lower_bracket_pos hγ
  have hB : 0 < 2*Real.log (Real.log (X^(351/860 : ℝ))/Real.log (X^(1/(43/5 : ℝ)))-1) -
      3*Real.exp (-γ)*(113/100000)*116*Real.exp (2-Real.log (X^(351/860 : ℝ))/Real.log (X^(1/(43/5 : ℝ)))) := by
    rw [hs]
    norm_num at *
    exact hb
  have h := lower_sieve_count_with_squarefree_remainder hsq hsieve hform hmertens hA
    (by intro q hq; have he := Finset.mem_singleton.mp hq; subst q; exact Nat.prime_two)
    (by linarith : 285 ≤ X^(1/(43/5 : ℝ))) hD
    (by rw [hs]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (window1_lower_coefficient hC).2 hadm
    (by rw [exceptionalProduct_two]; nlinarith : 10 ≤ exceptionalProduct {2}*X^(351/860 : ℝ)) hB
  simpa only [exceptionalProduct_two] using h

theorem lower_sieve_backup_window_numeric_main
    (hsq : SquarefreeCountInput)
    {f C₂ : ℝ → ℝ} {γ X H : ℝ}
    (hsieve : PublishedLowerSieveInput f C₂) (hform : LowerClosedFormInput γ f)
    (hmertens : MertensLowerInput γ) (hC : LowerCoefficientInput C₂)
    (hpartial : PartialMertensInput 7080 (113/100000))
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hX : (N₀ : ℝ) ≤ X) (hγ : Real.exp (-γ) ≤ (gammaExpHi : ℝ))
    (hH : 0 < H) (harea : H*(areaLo : ℝ) ≤ A.card) :
    (1.25051056 : ℝ)*H/Real.log X -
      (43/150)*(6/Real.pi^2*(2*X^(351/860 : ℝ))+(1/2)*Real.sqrt (2*X^(351/860 : ℝ))) <
        (43/150 : ℝ)*(siftedSet A (X^(1/(43/5 : ℝ)))).card := by
  have h := lower_sieve_backup_window_count hsq hsieve hform hmertens hC hpartial hA hX hγ
  have hmain := lower_main_actual hX hγ hH harea
  linarith

end Oppermann.BackupWindow
