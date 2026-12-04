import Oppermann.Window1Reduction

/-! Uniform coefficient bounds for the weighted upper sieve in Window 1. -/
namespace Oppermann.Window1

theorem log_base_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (logNLo : ℝ) ≤ Real.log X := by
  have h := log_base_enclosure.1.le.trans (Real.log_le_log (by exact_mod_cast base_pos) hX)
  simpa [logNLo] using h

theorem inverse_log_cube_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    1/(Real.log X)^3 ≤ 1/(logNLo : ℝ)^3 := by
  have hl := log_base_uniform hX
  have h0 : (0 : ℝ) < logNLo := by norm_num [logNLo]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le hl 3)

theorem reciprocal_bound_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    0 ≤ weightedReciprocalBound X (87/10) (78/25) ∧
      weightedReciprocalBound X (87/10) (78/25) ≤ (wHi : ℝ) := by
  have hi := inverse_log_cube_uniform hX
  have hlo := log_ratio_enclosure.1
  have hhi := log_ratio_enclosure.2
  have hl := Real.log_pos (base_real_gt_one.trans_le hX)
  have hn : 0 ≤ 1/(Real.log X)^3 := by positivity
  unfold weightedReciprocalBound
  norm_num [wHi, logRatioHi, k1, k2, logNLo] at hi ⊢
  ring_nf at hi hn hlo hhi ⊢
  constructor <;> nlinarith

theorem upper_integral_bound :
    2/(1-2*(8/125 : ℝ))*(2*Real.log ((87/10)/(78/25)) +
      ((78/25)*(1-2*(8/125))-2)*Real.log
        ((1-2*(8/125)-2/(78/25))/(1-2*(8/125)-2/(87/10)))) ≤ (integralHi : ℝ) := by
  have h₁ := log_ratio_enclosure.2
  have h₂ := log_inner_enclosure.2
  norm_num [integralHi, alpha, k2, logRatioHi, logInnerHi]
  linarith

theorem upper_log_error_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    10*(87/10 : ℝ)^3/((1/2-8/125-1/(87/10))*(Real.log X)^3)*(1-(78/25)/(87/10)) ≤
      (vanlalngaiaHi : ℝ) := by
  have hi := inverse_log_cube_uniform hX
  norm_num [vanlalngaiaHi, k1, k2, alpha, logNLo] at hi ⊢
  ring_nf at hi ⊢
  linarith

theorem upper_gamma_factor_identity :
    (87/10 : ℝ)*(Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115*Real.exp 2)*
      sieveH ((87/10)*(1/2-1/(78/25)-8/125)) =
      (87/10)*Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115 := by
  have h := scaled_sieveH_ka
  calc
    _ = ((87/10)*Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115)*
      (Real.exp 2*sieveH ((87/10)*(1/2-1/(78/25)-8/125))) := by ring
    _ = _ := by rw [h]; ring

theorem upper_gamma_factor_bound :
    0 ≤ (87/10 : ℝ)*Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115 ∧
    (87/10 : ℝ)*Real.exp (-Real.eulerMascheroniConstant)*(113/100000)*115 ≤
      (k1 : ℝ)*(gammaExpHi : ℝ)*(eps : ℝ)*115 := by
  have h := euler_gamma_upper_bound
  constructor
  · positivity
  · norm_num [k1, gammaExpHi, eps] at h ⊢
    linarith

theorem upper_mertens_factor_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    0 ≤ mertensCorrection (min (X^(1/2-(8/125 : ℝ)-1/(78/25 : ℝ))) (X^(1/(87/10 : ℝ)))) ∧
    mertensCorrection (min (X^(1/2-(8/125 : ℝ)-1/(78/25 : ℝ))) (X^(1/(87/10 : ℝ)))) ≤ (mertHi : ℝ) := by
  have hx := base_real_gt_one.trans_le hX
  have hpow : X^(1/(87/10 : ℝ)) ≤ X^(1/2-(8/125 : ℝ)-1/(78/25 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  rw [min_eq_right hpow]
  have hl : (logZLo : ℝ) ≤ Real.log (X^(1/(87/10 : ℝ))) := by
    simpa [logZLo] using (log_cutoff_uniform hX).le
  have h0 : (0 : ℝ) < logZLo := by norm_num [logZLo]
  have hd : 2*(logZLo : ℝ)^2 ≤ 2*(Real.log (X^(1/(87/10 : ℝ))))^2 := by nlinarith
  have hi := one_div_le_one_div_of_le (by positivity : 0 < 2*(logZLo : ℝ)^2) hd
  unfold mertensCorrection
  constructor
  · positivity
  · norm_num [mertHi] at *
    linarith

end Oppermann.Window1
