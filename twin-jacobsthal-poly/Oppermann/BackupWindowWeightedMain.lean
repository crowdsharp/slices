import Oppermann.BackupWindowUpperConstants

/-! The main contribution in the uniform backup window weighted upper bound. -/
namespace Oppermann.BackupWindow

noncomputable def upperMainEnvelope : ℝ :=
  (integralHi : ℝ)+(vanlalngaiaHi : ℝ)+(k1 : ℝ)*(gammaExpHi : ℝ)*(eps : ℝ)*115*(wHi : ℝ)

theorem upper_main_envelope_pos : 0 < upperMainEnvelope := by
  norm_num [upperMainEnvelope, integralHi, vanlalngaiaHi, k1, k2, alpha,
    logRatioHi, logInnerHi, logNLo, gammaExpHi, eps, wHi]

theorem upper_main_envelope_numeric : (mertHi : ℝ)*upperMainEnvelope/3 < (1.07508735 : ℝ) := by
  have h : (m1Hi : ℝ) < ((1.07508735 : ℚ) : ℝ) := Rat.cast_lt.mpr (by convert m1_bound using 1 <;> norm_num)
  norm_num [m1Hi] at h
  convert h using 1 <;> dsimp only [upperMainEnvelope] <;> push_cast <;> ring

theorem weighted_main_envelope {H X : ℝ} (hX : (N₀ : ℝ) ≤ X) (hH : 0 ≤ H) :
    weightedSieveMain H X (43/5) (157/50) (13/200)
      (Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115*Real.exp 2) ≤
      H/Real.log X*upperMainEnvelope := by
  have hI := upper_integral_bound
  have hE := upper_log_error_uniform hX
  have hW := reciprocal_bound_uniform hX
  have hG := upper_gamma_factor_bound
  have hprod := mul_le_mul hG.2 hW.2 hW.1
    (by norm_num [k1, gammaExpHi, eps] : (0 : ℝ) ≤ (k1 : ℝ)*(gammaExpHi : ℝ)*(eps : ℝ)*115)
  rw [weightedSieveMain_closed_form, upper_gamma_factor_identity]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hH (Real.log_pos (base_real_gt_one.trans_le hX)).le)
  dsimp [upperMainEnvelope]
  linarith

theorem weighted_main_numeric {H X : ℝ} (hX : (N₀ : ℝ) ≤ X) (hH : 0 < H) :
    mertensCorrection (min (X^(1/2-(13/200 : ℝ)-1/(157/50 : ℝ))) (X^(1/(43/5 : ℝ)))) *
      weightedSieveMain H X (43/5) (157/50) (13/200)
        (Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115*Real.exp 2)/3 <
      (1.07508735 : ℝ)*H/Real.log X := by
  have hM := upper_mertens_factor_uniform hX
  have hmain := weighted_main_envelope hX hH.le
  have hscale := div_pos hH (Real.log_pos (base_real_gt_one.trans_le hX))
  have h := (mul_le_mul_of_nonneg_left hmain hM.1).trans
    (mul_le_mul_of_nonneg_right hM.2 (mul_pos hscale upper_main_envelope_pos).le)
  have hn := mul_lt_mul_of_pos_right upper_main_envelope_numeric hscale
  ring_nf at h hn ⊢
  linarith only [h, hn]

end Oppermann.BackupWindow
