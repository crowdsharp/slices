import BrunTitchmarsh.OriginTransfer

/-! An elementary fourth-root estimate absorbs the origin error in the
strict +2.42 denominator, uniformly throughout the analytic regime. -/
namespace BrunTitchmarsh

theorem log_add_three_le_fourth_root {y : ℝ} (hy : 1099511627776 ≤ y) :
    Real.log y + 3 ≤ Real.sqrt (Real.sqrt y) / 25 := by
  have hy0 : 0 ≤ y := by linarith
  have hs : (1048576 : ℝ) ≤ Real.sqrt y :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hr : (1024 : ℝ) ≤ Real.sqrt (Real.sqrt y) :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hrpos : 0 < Real.sqrt (Real.sqrt y) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.sqrt y) / 1024 by positivity)
  have h1024 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 10
    norm_num at h
    exact h
  rw [Real.log_div hrpos.ne' (by norm_num), Real.log_sqrt (Real.sqrt_nonneg y),
    Real.log_sqrt hy0, h1024] at hlog
  have ht := log_two_upper
  linarith

theorem analytic_denominator_product_bound {y : ℝ} (hy : 1099511627776 ≤ y) :
    (Real.log y + 121 / 50) * (Real.log y + 24213 / 10000) ≤ Real.sqrt y / 625 := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hr := log_add_three_le_fourth_root hy
  have hprod : (Real.log y + 121 / 50) * (Real.log y + 24213 / 10000) ≤
      (Real.log y + 3)^2 := by nlinarith
  have hs := Real.sq_sqrt (Real.sqrt_nonneg y)
  have hr0 := Real.sqrt_nonneg (Real.sqrt y)
  have hsq : (Real.log y + 3)^2 ≤ Real.sqrt y / 625 := by nlinarith
  exact hprod.trans hsq

theorem analytic_origin_error_absorbed {y : ℝ} (hy : 1099511627776 ≤ y) :
    2 * y / (Real.log y + 24213 / 10000) + analyticLevel y <
      2 * y / (Real.log y + 121 / 50) := by
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hD0 : 0 < Real.log y + 121 / 50 := by linarith
  have hD1 : 0 < Real.log y + 24213 / 10000 := by linarith
  have hprod0 := mul_pos hD0 hD1
  have hW := analyticLevel_le_sqrt hy0
  have hprod := analytic_denominator_product_bound hy
  have hs := Real.sq_sqrt hy0
  have he : analyticLevel y * ((Real.log y + 121 / 50) * (Real.log y + 24213 / 10000)) ≤
      y / 625 := by
    have h := mul_le_mul hW hprod hprod0.le (Real.sqrt_nonneg y)
    nlinarith
  have hsmall : analyticLevel y < ((13 / 5000 : ℝ) * y) /
      ((Real.log y + 121 / 50) * (Real.log y + 24213 / 10000)) := by
    apply (lt_div_iff₀ hprod0).mpr
    linarith
  have hid : 2 * y / (Real.log y + 121 / 50) - 2 * y / (Real.log y + 24213 / 10000) =
      ((13 / 5000 : ℝ) * y) /
        ((Real.log y + 121 / 50) * (Real.log y + 24213 / 10000)) := by
    field_simp
    ring
  linarith

/-- The complete analytic range: the starting point has no sieve-level restriction. -/
theorem primeCounting_analytic_all_origins {x y : ℝ} (hy : 162000000000000 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) :=
  (primeCounting_analytic_with_origin_error hy).trans_lt
    (analytic_origin_error_absorbed (by linarith))

/-- The same bound with subtraction in the reals, in the manuscript's notation. -/
theorem primeCounting_sub_analytic_all_origins {x y : ℝ} (hy : 162000000000000 ≤ y) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2 * y / (Real.log y + 121 / 50) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x + y by linarith))
  simpa only [intervalPrimeCount, Nat.cast_sub hm] using
    (primeCounting_analytic_all_origins (x := x) hy)

/-- For nonnegative origins, this is the cardinality of the prime interval (x,x+y]. -/
theorem primeInterval_card_analytic {x y : ℝ} (hx : 0 ≤ x) (hy : 162000000000000 ≤ y) :
    ((primeInterval x y).card : ℝ) < 2 * y / (Real.log y + 121 / 50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_analytic_all_origins hy

end BrunTitchmarsh
