import Goldbach.V61ExplicitScaleChecks

/-! Exact arithmetic for the evening edition's stated profile and score. -/

namespace Goldbach.ExplicitP2P3

open TwinBrunSieve

noncomputable section

private theorem log_ten_lower_evening : (23025/10000 : ℝ) ≤ Real.log 10 := by
  have h := rational_log_certificate (x := 10) (q := 5/4)
    (lo := 23025/10000) (hi := 231/100) 3 10
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,
      rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,
      rationalLogError,Finset.sum_range_succ,abs_div])
  convert h.1 using 2
  norm_num

theorem log_cutoff_lower_evening {M : ℝ} (hM : 10^2300 ≤ M) :
    (7787/10 : ℝ) ≤ Real.log (sieveCutoff M) := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 10^2300) hM
  rw [Real.log_pow] at h
  rw [log_cutoff_at_threshold hM]
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_ten_lower_evening]

theorem displayed_profile_budget_evening {M : ℝ} (hM : 10^2300 ≤ M) :
    displayedProfileBudget (sieveCutoff M) ≤
      1/(Real.log (sieveCutoff M))^2+(1/10^18 : ℝ) ∧
    displayedProfileBudget (sieveCutoff M) < (165/10^8 : ℝ) := by
  let z := sieveCutoff M
  have hz0 : 0 < z := by linarith only [cutoff_ge_at_threshold hM]
  have hL : (7787/10 : ℝ) ≤ Real.log z := log_cutoff_lower_evening hM
  have hL₀ : (778 : ℝ) ≤ Real.log z := by linarith only [hL]
  have he := Real.sum_le_exp_of_nonneg (x := (778 : ℝ)) (by norm_num) 11
  have hterm : (778 : ℝ)^10 / (Nat.factorial 10 : ℝ) ≤
      ∑ i ∈ Finset.range 11, (778 : ℝ)^i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun j => (778 : ℝ)^j/(j.factorial : ℝ)) (fun _ _ => by positivity) (by decide : 10 ∈ Finset.range 11)
  have hz : (10^20 : ℝ) ≤ z :=
    (show (10^20 : ℝ) ≤ 778^10 / (Nat.factorial 10 : ℝ) by norm_num [Nat.factorial]).trans
      (hterm.trans (he.trans ((Real.exp_le_exp.mpr hL₀).trans_eq (Real.exp_log hz0))))
  have hz' : (9*10^19 : ℝ) ≤ z-1 := by linarith only [hz]
  have hlogSq : (7787/10 : ℝ)^2 ≤ (Real.log z)^2 := pow_le_pow_left₀ (by norm_num) hL 2
  have hl := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<(7787/10)^2) hlogSq
  have hzInv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<10^20) hz
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤64)
    (by norm_num : (0 : ℝ)<325*(9*10^19))
    (mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ)≤325))
  have h₄ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤1920)
    (by norm_num : (0 : ℝ)<1001*(9*10^19)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz' 2) (by norm_num : (0 : ℝ)≤1001))
  have hratio : z/(z-1) ≤ 2 := by
    apply (div_le_iff₀ (by linarith only [hz])).mpr
    linarith only [hz]
  have hmain := mul_le_mul hratio (add_le_add h₃ h₄)
    (show 0≤64/(325*(z-1))+1920/(1001*(z-1)^2) from
      add_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith only [hz'])))
        (div_nonneg (by norm_num) (by positivity))) (by norm_num : (0 : ℝ)≤2)
  have hsmall : 1/z + z/(z-1)*(64/(325*(z-1))+1920/(1001*(z-1)^2)) ≤ (1/10^18 : ℝ) :=
    (add_le_add hzInv hmain).trans (by norm_num)
  have hc : displayedProfileBudget z ≤ 1/(Real.log z)^2+(1/10^18 : ℝ) := by
    unfold displayedProfileBudget
    linarith only [hsmall]
  exact ⟨hc,hc.trans_lt ((add_le_add_right hl _).trans_lt (by norm_num))⟩

/-- The displayed values alone give the new net score. -/
theorem evening_displayed_net_arithmetic {lower p2 p3 rem : ℝ}
    (hlo : 0.9680321 ≤ lower) (h₂ : p2 ≤ 0.7010117)
    (h₃ : p3 ≤ 0.2662667) (hr : rem ≤ 0.0001726) :
    (0.0005811 : ℝ) ≤ lower-p2-p3-rem := by
  linarith only [hlo,h₂,h₃,hr]

theorem evening_displayed_density_arithmetic :
    (115.47 : ℝ) < (6.8 : ℝ)^2*2.497287 := by norm_num

/-- Read the printed coefficients from the stated sharper density and
the arithmetic net after the three certified debits. -/
theorem evening_displayed_multiplicity_arithmetic {M lower p2 p3 rem d : ℝ}
    (hM : 10^2300 ≤ M) (hlo : 0.9680321 ≤ lower) (h₂ : p2 ≤ 0.7010117)
    (h₃ : p3 ≤ 0.2662667) (hr : rem ≤ 0.0001726)
    (hd : (6.8 : ℝ)^2*2.497287 ≤ d) :
    0.01118*M ≤ (lower-p2-p3-rem)*d*((M-15)/6) ∧
    0.00559*M ≤ (lower-p2-p3-rem)*d*((M-26)/12) := by
  have hn : (0.000581 : ℝ) ≤ lower-p2-p3-rem :=
    (by norm_num : (0.000581 : ℝ) ≤ 0.0005811).trans (evening_displayed_net_arithmetic hlo h₂ h₃ hr)
  have hd' := evening_displayed_density_arithmetic.le.trans hd
  have hprod := mul_le_mul hn hd' (by norm_num : (0 : ℝ) ≤ 115.47) ((by norm_num : (0 : ℝ) ≤ 0.000581).trans hn)
  have hbig := (by norm_num : (26 : ℝ) ≤ 10^2300).trans hM
  have h := sufficient_window_constants hM
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hprod (by linarith only [hbig])),
    h.2.trans (mul_le_mul_of_nonneg_right hprod (by linarith only [hbig]))⟩

end

end Goldbach.ExplicitP2P3
