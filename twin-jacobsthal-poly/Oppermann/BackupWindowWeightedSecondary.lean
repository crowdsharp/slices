import Oppermann.BackupWindowUpperConstants

/-! Uniform numerical bound for the secondary weighted-sieve contribution. -/
namespace Oppermann.BackupWindow

noncomputable def upperSecondaryEnvelope : ℝ :=
  (1-(k2 : ℝ)/(k1 : ℝ))*(2*(k1 : ℝ)/(ka : ℝ)+(k1 : ℝ)*(gammaExpHi : ℝ)*(eps : ℝ)*115)

theorem upper_secondary_envelope_pos : 0 < upperSecondaryEnvelope := by
  norm_num [upperSecondaryEnvelope, k1, k2, ka, alpha, gammaExpHi, eps]

theorem upper_secondary_envelope_numeric :
    (mertHi : ℝ)*(rhoHi : ℝ)*(yPowerHi : ℝ)*upperSecondaryEnvelope/3 < (0.00000367 : ℝ) := by
  have h : (m2Hi : ℝ) < ((0.00000367 : ℚ) : ℝ) := Rat.cast_lt.mpr (by convert m2_bound using 1 <;> norm_num)
  norm_num [m2Hi] at h
  convert h using 1 <;> dsimp only [upperSecondaryEnvelope] <;> push_cast <;> ring

theorem weighted_secondary_envelope {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    weightedSieveSecondary X (43/5) (157/50) (13/200)
      (Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115*Real.exp 2) ≤
      X^(1/(157/50 : ℝ))/Real.log X*upperSecondaryEnvelope := by
  have hG := upper_gamma_factor_bound
  have hxpos := (base_real_gt_one.trans_le hX).trans' zero_lt_one
  have hlog := Real.log_pos (base_real_gt_one.trans_le hX)
  rw [weightedSieveSecondary_closed_form, upper_gamma_factor_identity]
  have h : (1-(157/50 : ℝ)/(43/5))*
      (2*(43/5)/((43/5)*(1/2-1/(157/50)-13/200)) +
       (43/5)*Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115) ≤ upperSecondaryEnvelope := by
    norm_num [upperSecondaryEnvelope, k1, k2, ka, alpha, gammaExpHi, eps] at hG ⊢
    linarith [hG.2]
  convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X^(1/(157/50 : ℝ))/Real.log X) using 1 <;> ring

theorem weighted_secondary_numeric {N X : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N) :
    mertensCorrection (min (X^(1/2-(13/200 : ℝ)-1/(157/50 : ℝ))) (X^(1/(43/5 : ℝ)))) *
      weightedSieveSecondary X (43/5) (157/50) (13/200)
        (Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115*Real.exp 2)/3 <
      (0.00000367 : ℝ)*Real.sqrt N/Real.log X := by
  have hX := hN.trans hXlo.le
  have hlog := Real.log_pos (base_real_gt_one.trans_le hX)
  have hxpos := (base_real_gt_one.trans_le hX).trans' zero_lt_one
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hs := Real.sqrt_pos.mpr hNpos
  have hM := upper_mertens_factor_uniform hX
  have hsec := weighted_secondary_envelope hX
  have hy := (div_lt_iff₀ hs).mp (y_power_uniform hN hXlo hXhi)
  have h := (mul_le_mul_of_nonneg_left hsec hM.1).trans
    (mul_le_mul_of_nonneg_right hM.2
      (mul_nonneg (by positivity) upper_secondary_envelope_pos.le))
  have hcoeff : 0 ≤ (mertHi : ℝ)*upperSecondaryEnvelope/Real.log X := by
    have hm : (0 : ℝ) ≤ mertHi := by norm_num [mertHi, logZLo]
    exact div_nonneg (mul_nonneg hm upper_secondary_envelope_pos.le) hlog.le
  have hp := mul_le_mul_of_nonneg_right hy.le hcoeff
  have hn := mul_lt_mul_of_pos_right upper_secondary_envelope_numeric (div_pos hs hlog)
  ring_nf at h hp hn ⊢
  linarith only [h, hp, hn]

end Oppermann.BackupWindow
