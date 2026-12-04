import BrunTitchmarsh.PowerIntervalIdentities
import BrunTitchmarsh.PowerIntervalLogBounds
import BrunTitchmarsh.ShiftedOriginBounds

/-! Square and cubic open-interval upper bounds, with numerical coverage explicit. -/
namespace BrunTitchmarsh

theorem square_interval_242_verified_ranges {n : ℕ} (hn : 26 ≤ n)
    (hr : 2*(n : ℝ) ≤ 800000000 ∨ 162000000000000 ≤ 2*(n : ℝ)) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_verified_ranges (x := (n : ℝ)^2) (sq_nonneg _) (by linarith) hr
  convert h using 1
  ring

theorem square_interval_decimal_chain {n : ℕ} (hn : 26 ≤ n)
    (hr : 2*(n : ℝ) ≤ 800000000 ∨ 162000000000000 ≤ 2*(n : ℝ)) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) ∧
      4*(n : ℝ)/(Real.log (2*(n : ℝ))+121/50) < 4*(n : ℝ)/(Real.log n+31131/10000) :=
  ⟨square_interval_242_verified_ranges hn hr,
    square_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega))⟩

theorem square_interval_twin_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+twinSharpConstant) := by
  rw [square_interval_count_eq]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_shifted3_sharp (x := (n : ℝ)^2) (y := 2*(n : ℝ)) (by nlinarith) (by linarith)
  convert h using 1
  ring

theorem square_interval_24225 {n : ℕ} (hn : 26 ≤ n) (hu : n ≤ 13000) :
    openNatPrimeCount (n^2) ((n+1)^2) < 4*(n : ℝ)/(Real.log (2*(n : ℝ))+969/400) := by
  rw [square_interval_count_eq]
  have hnR : (26 : ℝ) ≤ n := by exact_mod_cast hn
  have huR : (n : ℝ) ≤ 13000 := by exact_mod_cast hu
  have h := primeCounting_24225_to_26000 (x := (n : ℝ)^2) (y := 2*(n : ℝ))
    (sq_nonneg _) (by linarith) (by linarith)
  convert h using 1
  ring

theorem cubic_interval_242_verified_ranges {n : ℕ} (hn : 4 ≤ n)
    (hr : 3*(n : ℝ)*(n+1) ≤ 800000000 ∨ 162000000000000 ≤ 3*(n : ℝ)*(n+1)) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+121/50) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_242_verified_ranges (x := (n : ℝ)^3) (by positivity) (by nlinarith) hr
  convert h using 1
  ring

theorem cubic_interval_decimal_bound {n : ℕ} (hn : 4 ≤ n)
    (hr : 3*(n : ℝ)*(n+1) ≤ 800000000 ∨ 162000000000000 ≤ 3*(n : ℝ)*(n+1)) :
    openNatPrimeCount (n^3) ((n+1)^3) < 6*(n : ℝ)*(n+1)/(2*Real.log n+17593/5000) :=
  (cubic_interval_242_verified_ranges hn hr).trans
    (cubic_ratio_decimal_bound (by exact_mod_cast (show 1≤n by omega)))

theorem cubic_interval_twin_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+twinSharpConstant) := by
  rw [cubic_interval_count_eq]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (4 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have hx : (3 : ℝ) ≤ (n : ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left hn2 (show 0≤(n:ℝ) by positivity)]
  have h := primeCounting_shifted3_sharp hx (show 1 < 3*(n : ℝ)*(n+1) by nlinarith)
  convert h using 1
  ring

theorem cubic_interval_24225 {n : ℕ} (hn : 4 ≤ n) (hu : 3*(n : ℝ)*(n+1) ≤ 26000) :
    openNatPrimeCount (n^3) ((n+1)^3) <
      6*(n : ℝ)*(n+1)/(Real.log (3*(n : ℝ)*(n+1))+969/400) := by
  rw [cubic_interval_count_eq]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := primeCounting_24225_to_26000 (x := (n : ℝ)^3) (by positivity) (by nlinarith) hu
  convert h using 1
  ring

end BrunTitchmarsh
