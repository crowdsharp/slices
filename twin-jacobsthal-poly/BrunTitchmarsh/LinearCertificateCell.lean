import BrunTitchmarsh.FiniteSieveCertificates
import BrunTitchmarsh.OriginTransfer

/-! A conservative continuous-cell criterion with exact near-origin cost.
This does not assume concavity or certify the remaining finite cells. -/
namespace BrunTitchmarsh

theorem intervalPrimeCount_le_shifted_exact {x y W : ℝ} (hx : x ≤ W) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ intervalPrimeCount W y + (Nat.primeCounting ⌊W⌋₊ : ℝ) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show W ≤ W + y by linarith))
  have hn : Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ ≤
      (Nat.primeCounting ⌊W + y⌋₊ - Nat.primeCounting ⌊W⌋₊) + Nat.primeCounting ⌊W⌋₊ := by
    rw [Nat.sub_add_cancel hm]
    exact (Nat.sub_le _ _).trans
      (Nat.monotone_primeCounting (Nat.floor_mono (by linarith)))
  unfold intervalPrimeCount
  exact_mod_cast hn

theorem primeCounting_linear_all_origins {y W a b : ℝ} (hy : 0 ≤ y)
    (hfar : ∀ z : ℝ, W ≤ z → intervalPrimeCount z y ≤ a * y + b) (x : ℝ) :
    intervalPrimeCount x y ≤ a * y + b + (Nat.primeCounting ⌊W⌋₊ : ℝ) := by
  by_cases hx : W ≤ x
  · exact (hfar x hx).trans (le_add_of_nonneg_right (by positivity))
  · exact (intervalPrimeCount_le_shifted_exact (le_of_not_ge hx) hy).trans
      (add_le_add_right (hfar W le_rfl) _)

/-- The left endpoint controls b/y, while a certified log upper bound controls
the denominator on the entire cell. -/
theorem linear_envelope_log_cell {P y l a b L C : ℝ}
    (hl : 0 < l) (hyl : l ≤ y) (hb : 0 ≤ b)
    (hD : 0 < Real.log y + C) (hlog : Real.log y ≤ L)
    (hnum : (a * l + b) * (L + C) < 2 * l)
    (hP : P ≤ a * y + b) : P < 2 * y / (Real.log y + C) := by
  have hy : 0 < y := hl.trans_le hyl
  have hH : 0 < L + C := by linarith
  have hcancel : (b / l) * l = b := div_mul_cancel₀ b hl.ne'
  have hbound : a * y + b ≤ (a + b / l) * y := by
    have hmono := mul_le_mul_of_nonneg_left hyl (div_nonneg hb hl.le)
    nlinarith
  have hmid : (a + b / l) * (L + C) < 2 := by
    have hid : ((a + b / l) * (L + C)) * l = (a * l + b) * (L + C) := by
      nlinarith
    nlinarith
  have ht : (a + b / l) * y < 2 * y / (L + C) := by
    apply (lt_div_iff₀ hH).mpr
    nlinarith [mul_lt_mul_of_pos_right hmid hy]
  exact ((hP.trans hbound).trans_lt ht).trans_le
    (div_le_div_of_nonneg_left (by positivity) hD (by linarith))

theorem log_30100_upper : Real.log (30100 : ℝ) ≤ (103123 / 10000 : ℝ) := by
  have hs := (logSeries_bounds (q := 3429 / 11621) (by norm_num) (by norm_num) 12).2
  norm_num at hs
  have heq : Real.log (30100 : ℝ) = 14 * Real.log 2 + Real.log (7525 / 4096 : ℝ) := by
    have hpow := Real.log_pow (2 : ℝ) 14
    norm_num at hpow
    rw [← hpow, ← Real.log_mul (by norm_num : (16384 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  have hrat : (14 : ℚ) * (693147180560 / 1000000000000) +
      logSeries (3429 / 11621) 12 + logSeriesError (3429 / 11621) 12 ≤ 103123 / 10000 := by
    norm_num [logSeries, logSeriesError, Finset.sum_range_succ]
  have hr := (Rat.cast_le (K := ℝ)).mpr hrat
  push_cast at hr
  have ht := log_two_upper
  rw [heq]
  linarith

set_option maxRecDepth 4096 in
theorem primeCounting_70_exact : Nat.primeCounting 70 = 19 := by decide

theorem primeCounting_sieve70_all_origins {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (8 / 35 : ℝ) * 1000000000000 * y / 1582507815766 +
      (106 / 35 : ℝ) * (17165015631552 / 1582507815766)^2 + 19 := by
  have h := primeCounting_linear_all_origins (W := 70)
    (a := (8 / 35 : ℝ) * 1000000000000 / 1582507815766)
    (b := (106 / 35 : ℝ) * (17165015631552 / 1582507815766)^2) hy
    (fun z hz => by convert primeCounting_sieve70 hz hy using 1; ring) x
  norm_num only [Nat.floor_ofNat, primeCounting_70_exact, Nat.cast_ofNat] at h
  convert h using 1
  ring

/-- First continuous finite-range cell, including every near-origin interval. -/
theorem primeCounting_first_finite_cell {x y : ℝ}
    (hyl : 30000 ≤ y) (hyu : y ≤ 30100) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  have hlog : Real.log y ≤ (103123 / 10000 : ℝ) :=
    (Real.log_le_log (by linarith) hyu).trans log_30100_upper
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply linear_envelope_log_cell (l := 30000)
    (a := (8 / 35 : ℝ) * 1000000000000 / 1582507815766)
    (b := (106 / 35 : ℝ) * (17165015631552 / 1582507815766)^2 + 19)
    (by norm_num) hyl (by positivity) (by linarith) hlog (by norm_num)
  convert primeCounting_sieve70_all_origins (x := x) (by linarith : 0 ≤ y) using 1
  ring

theorem primeInterval_card_first_finite_cell {x y : ℝ} (hx : 0 ≤ x)
    (hyl : 30000 ≤ y) (hyu : y ≤ 30100) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + 121 / 50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_first_finite_cell hyl hyu

end BrunTitchmarsh
