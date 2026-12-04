import BrunTitchmarsh.CertifiedAnalyticWindows
import BrunTitchmarsh.GlobalShifted2315

/-! Explicit strong tail and the reduced +2.42 gap, with all prior results retained. -/
namespace BrunTitchmarsh

/-- The stronger +2.4225 floor has a fully explicit all-origin analytic tail. -/
theorem primeCounting_24225_explicit_analytic_all_origins {x y : ℝ}
    (hy : 58309200000000 ≤ y) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  by_cases h0 : y ≤ 647880000000000
  · exact strong3000_all_origins hy h0
  by_cases h1 : y ≤ 6461800000000000000
  · exact strong10000_all_origins (by linarith) h1
  · exact strong_infinite_all_origins (by linarith)

/-- A smaller explicit analytic threshold for the +2.42 manuscript bound. -/
theorem primeCounting_242_tight_analytic_all_origins {x y : ℝ}
    (hy : 23423846000000 ≤ y) :
    intervalPrimeCount x y < 2*y/(Real.log y+121/50) := by
  by_cases h0 : y ≤ 25954400000000
  · exact tight1900_all_origins hy h0
  by_cases h1 : y ≤ 58386600000000
  · exact tight2000_all_origins (by linarith) h1
  · apply primeCounting_weaken_shift (by linarith) _
      (by norm_num : (121/50 : ℝ) ≤ 969/400)
      (primeCounting_24225_explicit_analytic_all_origins (by linarith))
    have := Real.log_nonneg (show 1 ≤ y by linarith)
    linarith

theorem primeCounting_242_tight_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hRange : y ≤ 80000000000 ∨ 23423846000000 ≤ y) :
    intervalPrimeCount x y < 2 * y / (Real.log y + 121 / 50) := by
  rcases hRange with hfinite | hanalytic
  · exact primeCounting_242_to_80000000000 hx hy hfinite
  · exact primeCounting_242_tight_analytic_all_origins hanalytic

theorem oppermann_242_verified_ranges_tight {n : ℕ} (hn : 51 ≤ n)
    (hr : (n : ℝ) ≤ 80000000000 ∨ 23423846000000 ≤ (n : ℝ)) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+121/50) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+121/50) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_242_tight_verified_ranges (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega)) hr

theorem square_interval_242_verified_ranges_tight {n : ℕ} (hn : 26 ≤ n)
    (hr : 2*(n : ℝ) ≤ 80000000000 ∨ 23423846000000 ≤ 2*(n : ℝ)) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_tight_verified_ranges (x := (n : ℝ)^2) (sq_nonneg _) (by linarith) hr
  convert h using 1
  ring

theorem square_interval_decimal_chain_tight {n : ℕ} (hn : 26 ≤ n)
    (hr : 2*(n : ℝ) ≤ 80000000000 ∨ 23423846000000 ≤ 2*(n : ℝ)) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) ∧
      4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) < 4*(n : ℝ)/(Real.log n+31131/10000) :=
  ⟨square_interval_242_verified_ranges_tight hn hr,
    square_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega))⟩

theorem cubic_interval_242_verified_ranges_tight {n : ℕ} (hn : 4 ≤ n)
    (hr : 3*(n : ℝ)*(n+1) ≤ 80000000000 ∨ 23423846000000 ≤ 3*(n : ℝ)*(n+1)) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+121/50) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_tight_verified_ranges (x := (n : ℝ)^3) (by positivity) (by nlinarith) hr
  convert h using 1
  ring

theorem cubic_interval_decimal_bound_tight {n : ℕ} (hn : 4 ≤ n)
    (hr : 3*(n : ℝ)*(n+1) ≤ 80000000000 ∨ 23423846000000 ≤ 3*(n : ℝ)*(n+1)) :
    openNatPrimeCount (n^3) ((n+1)^3) < 6*(n : ℝ)*(n+1)/(2*Real.log n+17593/5000) :=
  (cubic_interval_242_verified_ranges_tight hn hr).trans
    (cubic_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega)))

theorem primeCounting_real_power_242_tight {x θ : ℝ} (hx : 0 < x) (hy : 50 < x^θ)
    (hr : x^θ ≤ 80000000000 ∨ 23423846000000 ≤ x^θ) :
    intervalPrimeCount x (x^θ) < 2*x^θ/(θ*Real.log x+121/50) := by
  simpa only [Real.log_rpow hx] using primeCounting_242_tight_verified_ranges hx.le hy hr

theorem quotient_sifting_242_tight {x h p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hy : 50 < h/p)
    (hr : h/p ≤ 80000000000 ∨ 23423846000000 ≤ h/p) :
    intervalPrimeCount (x/p) (h/p) < (2*h/p)/(Real.log (h/p)+121/50) := by
  convert primeCounting_242_tight_verified_ranges (div_nonneg hx hp.le) hy hr using 1
  ring

theorem primeTriangularSum_242_verified_ranges_tight {x h : ℝ} (hx : 0 ≤ x) (hh : 50 < h)
    (hr : h ≤ 80000000000 ∨ 23423846000000 ≤ h) :
    primeTriangularSum x h < 2*h^2/(Real.log h+121/50) :=
  primeTriangularSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_tight_verified_ranges hx hh hr)

theorem primeHarmonicSum_242_verified_ranges_tight {x h : ℝ} (hx : 0 < x) (hh : 50 < h)
    (hr : h ≤ 80000000000 ∨ 23423846000000 ≤ h) :
    primeHarmonicSum x h < 2*h/(x*(Real.log h+121/50)) :=
  primeHarmonicSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_tight_verified_ranges hx.le hh hr)


theorem primeCounting_24225_explicit_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hr : y ≤ 80000000000 ∨ 58309200000000 ≤ y) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  rcases hr with hf | ha
  · exact primeCounting_24225_to_80000000000 hx hy hf
  · exact primeCounting_24225_explicit_analytic_all_origins ha

theorem primeCounting_sub_242_tight_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hr : y ≤ 80000000000 ∨ 23423846000000 ≤ y) :
    (Nat.primeCounting ⌊x+y⌋₊ : ℝ)-(Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2*y/(Real.log y+121/50) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x+y by linarith))
  simpa only [intervalPrimeCount,Nat.cast_sub hm] using primeCounting_242_tight_verified_ranges hx hy hr

theorem primeInterval_card_242_tight_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hr : y ≤ 80000000000 ∨ 23423846000000 ≤ y) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+121/50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_242_tight_verified_ranges hx hy hr

theorem primeCounting_sub_24225_explicit_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hr : y ≤ 80000000000 ∨ 58309200000000 ≤ y) :
    (Nat.primeCounting ⌊x+y⌋₊ : ℝ)-(Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2*y/(Real.log y+969/400) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x+y by linarith))
  simpa only [intervalPrimeCount,Nat.cast_sub hm] using primeCounting_24225_explicit_verified_ranges hx hy hr

theorem primeInterval_card_24225_explicit_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hr : y ≤ 80000000000 ∨ 58309200000000 ≤ y) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+969/400) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_24225_explicit_verified_ranges hx hy hr

theorem primeEffectiveShift_24225_explicit_verified_ranges {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) (hr : y ≤ 80000000000 ∨ 58309200000000 ≤ y) :
    (969/400 : ℝ) < primeEffectiveShift x y :=
  primeEffectiveShift_gt_of_bound_large_shift (by linarith) (by norm_num) (by linarith)
    (primeCounting_24225_explicit_verified_ranges hx hy hr)

theorem oppermann_24225_explicit_verified_ranges {n : ℕ} (hn : 51 ≤ n)
    (hr : (n : ℝ) ≤ 80000000000 ∨ 58309200000000 ≤ (n : ℝ)) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+969/400) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+969/400) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_24225_explicit_verified_ranges (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega)) hr

theorem square_interval_24225_explicit_verified_ranges {n : ℕ} (hn : 26 ≤ n)
    (hr : 2*(n : ℝ) ≤ 80000000000 ∨ 58309200000000 ≤ 2*(n : ℝ)) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+969/400) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_24225_explicit_verified_ranges (x := (n : ℝ)^2) (sq_nonneg _) (by linarith) hr
  convert h using 1
  ring

theorem cubic_interval_24225_explicit_verified_ranges {n : ℕ} (hn : 4 ≤ n)
    (hr : 3*(n : ℝ)*(n+1) ≤ 80000000000 ∨ 58309200000000 ≤ 3*(n : ℝ)*(n+1)) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+969/400) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_24225_explicit_verified_ranges (x := (n : ℝ)^3) (by positivity) (by nlinarith) hr
  convert h using 1
  ring

end BrunTitchmarsh
