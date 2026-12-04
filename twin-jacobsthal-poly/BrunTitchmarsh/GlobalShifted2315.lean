import BrunTitchmarsh.ShiftedAnalyticClosure
import BrunTitchmarsh.LargeRangeApplications
import BrunTitchmarsh.Shifted2315OriginSharpness

/-! Complete all-length +2.315 bounds and exact origin threshold. -/
namespace BrunTitchmarsh

theorem shifted_bridge_log_104000000000_upper :
    Real.log (104000000000 : ℝ) ≤ (253677 / 10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 104000000000) (k := 36) (N := 12)
    (R := 253677 / 10000) (by norm_num)
    (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem primeCounting_2315_bridge_to_104000000000 {x y : ℝ}
    (hyl : 80000000000 ≤ y) (hyu : y ≤ 104000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+463/200) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 80000000000) (u := 104000000000)
    (a := rungSlope 3236160029197) (b := rungError 3236160029197 23570127642516725 9592)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope, rungError]) (by linarith)
    large_bridge_log_80000000000_upper shifted_bridge_log_104000000000_upper
    (by norm_num [rungSlope, rungError]) (by norm_num [rungSlope, rungError])
  exact primeCounting_largeRung100000 (by linarith)

/-- Uniform in every nonnegative origin; no omitted length interval. -/
theorem primeCounting_2315_all_lengths {x y : ℝ} (hx : 0 ≤ x) (hy : 50 < y) :
    intervalPrimeCount x y < 2*y/(Real.log y+463/200) := by
  by_cases h0 : y ≤ 80000000000
  · exact primeCounting_2315_50_to_80000000000 hx hy h0
  by_cases h1 : y ≤ 104000000000
  · exact primeCounting_2315_bridge_to_104000000000 (by linarith) h1
  · exact primeCounting_2315_analytic_tail (by linarith)

/-- The manuscript's shifted +2.315 theorem, with no length-range hypothesis. -/
theorem primeCounting_shifted_2315_all_lengths {x y : ℝ} (hx : 5 ≤ x) (hy : 12 < y) :
    intervalPrimeCount x y < 2*y/(Real.log y+463/200) := by
  by_cases h : y ≤ 50
  · exact primeCounting_shifted_2315_small hx hy h
  · exact primeCounting_2315_all_lengths (by linarith) (by linarith)

theorem primeCounting_sub_shifted_2315_all_lengths {x y : ℝ} (hx : 5 ≤ x) (hy : 12 < y) :
    (Nat.primeCounting ⌊x+y⌋₊ : ℝ)-(Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2*y/(Real.log y+463/200) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x+y by linarith))
  simpa only [intervalPrimeCount,Nat.cast_sub hm] using primeCounting_shifted_2315_all_lengths hx hy

theorem primeInterval_card_shifted_2315_all_lengths {x y : ℝ} (hx : 5 ≤ x) (hy : 12 < y) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+463/200) := by
  rw [primeInterval_card_eq_primeCounting_sub (by linarith : 0 ≤ x) (by linarith)]
  exact primeCounting_shifted_2315_all_lengths hx hy

theorem primeEffectiveShift_2315_all_lengths {x y : ℝ} (hx : 5 ≤ x) (hy : 12 < y) :
    (463/200 : ℝ) < primeEffectiveShift x y :=
  primeEffectiveShift_gt_of_bound_large_shift (by linarith) (by norm_num) (by linarith)
    (primeCounting_shifted_2315_all_lengths hx hy)

/-- The origin threshold 5 is necessary and sufficient on the whole range y>12. -/
theorem shifted2315_origin_threshold_all_lengths_iff {x₀ : ℝ} :
    (∀ x y : ℝ, 0 < x → x₀ ≤ x → 12 < y →
      intervalPrimeCount x y < 2*y/(Real.log y+463/200)) ↔ 5 ≤ x₀ := by
  constructor
  · intro hb
    exact shifted2315_origin_threshold_necessary (fun x y hx hx₀ hy _ => hb x y hx hx₀ hy)
  · intro hx₀ x y _ hx hy
    exact primeCounting_shifted_2315_all_lengths (hx₀.trans hx) hy

theorem oppermann_2315_all_lengths {n : ℕ} (hn : 13 ≤ n) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+463/200) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+463/200) := by
  have hnR : (13 : ℝ) ≤ n := by exact_mod_cast hn
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_shifted_2315_all_lengths (by nlinarith) (by linarith)

theorem square_interval_2315_all_lengths {n : ℕ} (hn : 7 ≤ n) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+463/200) := by
  rw [square_interval_count_eq]
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_shifted_2315_all_lengths (x := (n : ℝ)^2) (by nlinarith)
    (y := 2*(n : ℝ)) (by linarith)
  convert h using 1
  ring

theorem cubic_interval_2315_all_lengths {n : ℕ} (hn : 2 ≤ n) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+463/200) := by
  rw [cubic_interval_count_eq]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (5 : ℝ) ≤ (n : ℝ)^3 := by nlinarith [sq_nonneg ((n : ℝ)-2)]
  have h := primeCounting_shifted_2315_all_lengths (x := (n : ℝ)^3) hx
    (y := 3*(n : ℝ)*(n+1)) (by nlinarith)
  convert h using 1
  ring

theorem primeCounting_real_power_2315_all_lengths {x θ : ℝ} (hx : 5 ≤ x) (hy : 12 < x^θ) :
    intervalPrimeCount x (x^θ) < 2*x^θ/(θ*Real.log x+463/200) := by
  simpa only [Real.log_rpow (show 0 < x by linarith)] using primeCounting_shifted_2315_all_lengths hx hy

theorem quotient_sifting_2315_all_lengths {x h p : ℝ} (hx : 5 ≤ x/p) (hy : 12 < h/p) :
    intervalPrimeCount (x/p) (h/p) < (2*h/p)/(Real.log (h/p)+463/200) := by
  convert primeCounting_shifted_2315_all_lengths hx hy using 1
  ring

theorem primeTriangularSum_2315_all_lengths {x h : ℝ} (hx : 5 ≤ x) (hh : 12 < h) :
    primeTriangularSum x h < 2*h^2/(Real.log h+463/200) :=
  primeTriangularSum_lt_of_prime_bound (by linarith) (by linarith)
    (primeCounting_shifted_2315_all_lengths hx hh)

theorem primeHarmonicSum_2315_all_lengths {x h : ℝ} (hx : 5 ≤ x) (hh : 12 < h) :
    primeHarmonicSum x h < 2*h/(x*(Real.log h+463/200)) :=
  primeHarmonicSum_lt_of_prime_bound (by linarith) (by linarith)
    (primeCounting_shifted_2315_all_lengths hx hh)

end BrunTitchmarsh
