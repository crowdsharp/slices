import BrunTitchmarsh.CompleteFiniteBridge
import BrunTitchmarsh.TightAnalyticAssembly

/-! Strict global bounds: the finite certificates overlap the analytic tail. -/
namespace BrunTitchmarsh

/-- The strengthened +2.4225 theorem, with no omitted interval of lengths. -/
theorem primeCounting_24225_all_lengths {x y : ℝ} (hx : 0 ≤ x) (hy : 50 < y) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  by_cases h0 : y ≤ 80000000000
  · exact primeCounting_24225_to_80000000000 hx hy h0
  by_cases h1 : y ≤ 58309200000000
  · exact primeCounting_complete_bridge (by linarith) h1
  · exact primeCounting_24225_explicit_analytic_all_origins (by linarith)

/-- The manuscript's +2.42 theorem follows from the stronger global bound. -/
theorem primeCounting_242_all_lengths {x y : ℝ} (hx : 0 ≤ x) (hy : 50 < y) :
    intervalPrimeCount x y < 2*y/(Real.log y+121/50) := by
  apply primeCounting_weaken_shift (by linarith) _
    (by norm_num : (121/50 : ℝ) ≤ 969/400) (primeCounting_24225_all_lengths hx hy)
  have := Real.log_nonneg (show 1 ≤ y by linarith)
  linarith

theorem oppermann_242_all_lengths {n : ℕ} (hn : 51 ≤ n) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+121/50) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+121/50) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_242_all_lengths (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega))

theorem square_interval_242_all_lengths {n : ℕ} (hn : 26 ≤ n) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_all_lengths (x := (n : ℝ)^2) (y := 2*(n : ℝ)) (sq_nonneg _) (by linarith)
  convert h using 1
  ring

theorem square_interval_decimal_chain_all_lengths {n : ℕ} (hn : 26 ≤ n) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) ∧
      4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) < 4*(n : ℝ)/(Real.log n+31131/10000) :=
  ⟨square_interval_242_all_lengths hn,
    square_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega))⟩

theorem cubic_interval_242_all_lengths {n : ℕ} (hn : 4 ≤ n) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+121/50) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_all_lengths (x := (n : ℝ)^3) (y := 3*(n : ℝ)*(n+1)) (by positivity) (by nlinarith)
  convert h using 1
  ring

theorem cubic_interval_decimal_bound_all_lengths {n : ℕ} (hn : 4 ≤ n) :
    openNatPrimeCount (n^3) ((n+1)^3) < 6*(n : ℝ)*(n+1)/(2*Real.log n+17593/5000) :=
  (cubic_interval_242_all_lengths hn).trans
    (cubic_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega)))

theorem primeCounting_real_power_242_all_lengths {x θ : ℝ} (hx : 0 < x) (hy : 50 < x^θ) :
    intervalPrimeCount x (x^θ) < 2*x^θ/(θ*Real.log x+121/50) := by
  simpa only [Real.log_rpow hx] using primeCounting_242_all_lengths hx.le hy

theorem quotient_sifting_242_all_lengths {x h p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hy : 50 < h/p) :
    intervalPrimeCount (x/p) (h/p) < (2*h/p)/(Real.log (h/p)+121/50) := by
  convert primeCounting_242_all_lengths (div_nonneg hx hp.le) hy using 1
  ring

theorem primeTriangularSum_242_all_lengths {x h : ℝ} (hx : 0 ≤ x) (hh : 50 < h) :
    primeTriangularSum x h < 2*h^2/(Real.log h+121/50) :=
  primeTriangularSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_all_lengths hx hh)

theorem primeHarmonicSum_242_all_lengths {x h : ℝ} (hx : 0 < x) (hh : 50 < h) :
    primeHarmonicSum x h < 2*h/(x*(Real.log h+121/50)) :=
  primeHarmonicSum_lt_of_prime_bound hx (by linarith) (primeCounting_242_all_lengths hx.le hh)

theorem primeCounting_sub_242_all_lengths {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) :
    (Nat.primeCounting ⌊x+y⌋₊ : ℝ)-(Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2*y/(Real.log y+121/50) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x+y by linarith))
  simpa only [intervalPrimeCount,Nat.cast_sub hm] using primeCounting_242_all_lengths hx hy

theorem primeInterval_card_242_all_lengths {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+121/50) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_242_all_lengths hx hy

theorem primeCounting_sub_24225_all_lengths {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) :
    (Nat.primeCounting ⌊x+y⌋₊ : ℝ)-(Nat.primeCounting ⌊x⌋₊ : ℝ) <
      2*y/(Real.log y+969/400) := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show x ≤ x+y by linarith))
  simpa only [intervalPrimeCount,Nat.cast_sub hm] using primeCounting_24225_all_lengths hx hy

theorem primeInterval_card_24225_all_lengths {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+969/400) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_24225_all_lengths hx hy

theorem primeEffectiveShift_24225_all_lengths {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) :
    (969/400 : ℝ) < primeEffectiveShift x y :=
  primeEffectiveShift_gt_of_bound_large_shift (by linarith) (by norm_num) (by linarith)
    (primeCounting_24225_all_lengths hx hy)

theorem oppermann_24225_all_lengths {n : ℕ} (hn : 51 ≤ n) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+969/400) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+969/400) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_24225_all_lengths (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega))

theorem square_interval_24225_all_lengths {n : ℕ} (hn : 26 ≤ n) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+969/400) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_24225_all_lengths (x := (n : ℝ)^2) (y := 2*(n : ℝ)) (sq_nonneg _) (by linarith)
  convert h using 1
  ring

theorem cubic_interval_24225_all_lengths {n : ℕ} (hn : 4 ≤ n) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+969/400) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_24225_all_lengths (x := (n : ℝ)^3) (y := 3*(n : ℝ)*(n+1)) (by positivity) (by nlinarith)
  convert h using 1
  ring

theorem primeCounting_real_power_24225_all_lengths {x θ : ℝ} (hx : 0 < x) (hy : 50 < x^θ) :
    intervalPrimeCount x (x^θ) < 2*x^θ/(θ*Real.log x+969/400) := by
  simpa only [Real.log_rpow hx] using primeCounting_24225_all_lengths hx.le hy

theorem quotient_sifting_24225_all_lengths {x h p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hy : 50 < h/p) :
    intervalPrimeCount (x/p) (h/p) < (2*h/p)/(Real.log (h/p)+969/400) := by
  convert primeCounting_24225_all_lengths (div_nonneg hx hp.le) hy using 1
  ring

theorem primeTriangularSum_24225_all_lengths {x h : ℝ} (hx : 0 ≤ x) (hh : 50 < h) :
    primeTriangularSum x h < 2*h^2/(Real.log h+969/400) :=
  primeTriangularSum_lt_of_prime_bound hx (by linarith) (primeCounting_24225_all_lengths hx hh)

theorem primeHarmonicSum_24225_all_lengths {x h : ℝ} (hx : 0 < x) (hh : 50 < h) :
    primeHarmonicSum x h < 2*h/(x*(Real.log h+969/400)) :=
  primeHarmonicSum_lt_of_prime_bound hx (by linarith) (primeCounting_24225_all_lengths hx.le hh)

end BrunTitchmarsh
