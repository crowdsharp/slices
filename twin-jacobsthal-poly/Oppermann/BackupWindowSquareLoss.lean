import Oppermann.BackupWindowLowerSieve

/-! The corrected prime-square loss, uniformly bounded throughout backup window. -/
namespace Oppermann.BackupWindow
open scoped BigOperators

theorem y_power_uniform {N X : ℝ} (hN : (N₀ : ℝ) ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N) :
    X^(1/(157/50 : ℝ))/Real.sqrt N < (rhoHi : ℝ)*(yPowerHi : ℝ) := by
  have h := normalized_remainder_power_bound (η := (1/(157/50 : ℝ)))
    (by exact_mod_cast base_pos) hN hXlo hXhi (by norm_num) (by norm_num)
  have hr : (1+2/Real.sqrt N₀)^(1/(157/50 : ℝ)) ≤ (rhoHi : ℝ) := by
    simpa [rhoHi] using (rho_power_real_bound (by norm_num : (1/(157/50 : ℝ)) ≤ 1)).le
  have hp : (N₀ : ℝ)^(-(57/314 : ℝ)) < (yPowerHi : ℝ) := by simpa [yPowerHi] using y_power_real
  have hb := (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (N₀ : ℝ)^(-(57/314 : ℝ)))).trans_lt
    (mul_lt_mul_of_pos_left hp (by norm_num [rhoHi] : (0 : ℝ) < rhoHi))
  norm_num at h hr hb ⊢
  exact h.trans_lt hb

theorem corrected_square_first_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    Real.log X/((X^(1/(43/5 : ℝ))-1)*Real.log (X^(1/(43/5 : ℝ))-1)) ≤
      (43/5 : ℝ)/(((zLo : ℝ)-1)*(1-1/(((zLo : ℝ)-1)*(logZLo : ℝ)))) := by
  have hz : (zLo : ℝ) ≤ X^(1/(43/5 : ℝ)) := by
    have h := (effective_cutoff_uniform hX).1.le.trans (min_le_right _ _)
    simpa [zLo] using h
  have hl : (logZLo : ℝ) ≤ Real.log (X^(1/(43/5 : ℝ))) := by
    simpa [logZLo] using (log_cutoff_uniform hX).le
  have h := shifted_prime_square_normalization (by norm_num [zLo] : (2 : ℝ) < zLo)
    hz (by norm_num [logZLo]) hl (by norm_num [zLo, logZLo])
  have hxpos : 0 < X := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hX
  have hb := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 43/5)
  rw [Real.log_rpow hxpos] at hb
  convert hb using 1 <;> ring

theorem prime_count_correction_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    1+3/(2*Real.log (X^(1/(157/50 : ℝ)))) ≤
      1+3*(157/50 : ℝ)/(2*(logNLo : ℝ)) := by
  have hxpos : 0 < X := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hX
  have hl : (logNLo : ℝ) ≤ Real.log X := by
    have h := log_base_enclosure.1.le.trans (Real.log_le_log (by exact_mod_cast base_pos) hX)
    simpa [logNLo] using h
  have h0 : (0 : ℝ) < logNLo := by norm_num [logNLo]
  have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3*(157/50))
    (by positivity : 0 < 2*(logNLo : ℝ)) (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 2))
  rw [Real.log_rpow hxpos]
  convert add_le_add_left hd 1 using 1 <;> ring

theorem square_loss_numeric (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {N X : ℝ} (hN : (N₀ : ℝ) ≤ N) (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N)
    {A : Finset ℕ} (hA : ConsecutivePositive A) (hcard : (A.card : ℝ) ≤ Real.sqrt N) :
    (43/150 : ℝ)*(∑ p ∈ primeWindow (X^(1/(43/5 : ℝ))) (X^(1/(157/50 : ℝ))),
      ((divisibleSet A (p^2)).card : ℝ)) < (0.000770 : ℝ)*Real.sqrt N/Real.log X := by
  let z := X^(1/(43/5 : ℝ))
  let y := X^(1/(157/50 : ℝ))
  have hX := hN.trans hXlo.le
  have hX1 := base_real_gt_one.trans_le hX
  have hXpos : 0 < X := by linarith
  have hlog := Real.log_pos hX1
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have hroot := Real.sqrt_pos.mpr hNpos
  have hz : 13 ≤ z := by
    have h := (effective_cutoff_uniform hX).2.trans_le (min_le_right _ _)
    dsimp [z]
    linarith
  have hzm : 0 < z-1 := by linarith
  have hzlog : 0 < Real.log (z-1) := Real.log_pos (by linarith)
  have hy : 1 < y := Real.one_lt_rpow hX1 (by norm_num)
  have hlogy := Real.log_pos hy
  have hraw := square_loss_from_published_bounds hprime hpi hA hcard hz hy
  have hscaled := mul_lt_mul_of_pos_right hraw (div_pos hlog hroot)
  have hlogeq : Real.log X = (157/50 : ℝ)*Real.log y := by
    dsimp [y]
    rw [Real.log_rpow hXpos]
    ring
  have heq : (Real.sqrt N*((222/100 : ℝ)/((z-1)*Real.log (z-1))) +
      y/Real.log y*(1+3/(2*Real.log y)))*(Real.log X/Real.sqrt N) =
        (222/100 : ℝ)*(Real.log X/((z-1)*Real.log (z-1))) +
        (157/50 : ℝ)*(y/Real.sqrt N)*(1+3/(2*Real.log y)) := by
    rw [hlogeq]
    field_simp only [hroot.ne', hlogy.ne', hzm.ne', hzlog.ne']
    <;> ring
  rw [heq] at hscaled
  have hfirst := mul_le_mul_of_nonneg_left (corrected_square_first_uniform hX)
    (by norm_num : (0 : ℝ) ≤ 222/100)
  have hpow := y_power_uniform hN hXlo hXhi
  have hcorr := prime_count_correction_uniform hX
  have hcnt := mul_le_mul (mul_le_mul_of_nonneg_left hpow.le (by norm_num : (0 : ℝ) ≤ 157/50)) hcorr
    (by positivity : 0 ≤ 1+3/(2*Real.log y))
    (by norm_num [rhoHi, yPowerHi] : (0 : ℝ) ≤ (157/50)*((rhoHi : ℝ)*(yPowerHi : ℝ)))
  have hb := hscaled.trans_le (add_le_add hfirst (by convert hcnt using 1 <;> ring))
  have hc : (correctedSquareHi : ℝ) < (0.000770 : ℝ) := by
    have h : (correctedSquareHi : ℝ) < ((0.000770 : ℚ) : ℝ) := Rat.cast_lt.mpr (by convert corrected_square_loss_bound using 1 <;> norm_num)
    norm_num at h ⊢
    exact h
  have htotal : (43/150 : ℝ)*((∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ))*
      (Real.log X/Real.sqrt N)) < 0.000770 := by
    have h := mul_lt_mul_of_pos_left hb (by norm_num : (0 : ℝ) < 43/150)
    apply h.trans
    convert hc using 1 <;> norm_num [correctedSquareHi, lam, k1, k2, zLo, logZLo, logNLo, rhoHi, yPowerHi]
  have hout := mul_lt_mul_of_pos_right htotal hroot
  apply (lt_div_iff₀ hlog).mpr
  change (43/150 : ℝ)*(∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ))*Real.log X < _
  convert hout using 1 <;> field_simp only [hroot.ne'] <;> ring

end Oppermann.BackupWindow
