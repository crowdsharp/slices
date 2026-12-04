import BrunTitchmarsh.PowerIntervalIdentities
import BrunTitchmarsh.ModerateRangeAssembly
import BrunTitchmarsh.ShiftedOriginBounds

/-! Upper bounds on both open Oppermann half-intervals; no assertion of prime existence. -/
namespace BrunTitchmarsh

theorem oppermann_bounds_of_interval_bound {n : ℕ} (hn : 2 ≤ n) {B : ℝ}
    (hb : ∀ x : ℝ, (n : ℝ)^2 ≤ x → intervalPrimeCount x n < B) :
    openNatPrimeCount (n^2) (n*(n+1)) < B ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < B := by
  rw [oppermann_lower_count_eq hn, oppermann_upper_count_eq]
  exact ⟨hb _ le_rfl, hb _ (by nlinarith [show (0 : ℝ) ≤ n by positivity])⟩

theorem oppermann_global_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+globalSharpConstant) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+globalSharpConstant) := by
  apply oppermann_bounds_of_interval_bound hn
  intro x hx
  exact primeCounting_global_sharp (le_trans (sq_nonneg _) hx) (by exact_mod_cast (show 1<n by omega))

theorem oppermann_twin_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+twinSharpConstant) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+twinSharpConstant) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply oppermann_bounds_of_interval_bound hn
  intro x hx
  exact primeCounting_shifted3_sharp (by nlinarith) (by linarith)

theorem oppermann_2315_verified_ranges {n : ℕ} (hn : 13 ≤ n)
    (hr : (n : ℝ) ≤ 800000000 ∨ 162000000000000 ≤ (n : ℝ)) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+463/200) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+463/200) := by
  have hnR : (13 : ℝ) ≤ n := by exact_mod_cast hn
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_shifted_2315_verified_ranges (by nlinarith) (by linarith) hr

theorem oppermann_242_verified_ranges {n : ℕ} (hn : 51 ≤ n)
    (hr : (n : ℝ) ≤ 800000000 ∨ 162000000000000 ≤ (n : ℝ)) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+121/50) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+121/50) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_242_verified_ranges (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega)) hr

theorem oppermann_24225_to_26000 {n : ℕ} (hn : 51 ≤ n) (hu : n ≤ 26000) :
    openNatPrimeCount (n^2) (n*(n+1)) < 2*(n : ℝ)/(Real.log n+969/400) ∧
      openNatPrimeCount (n*(n+1)) ((n+1)^2) < 2*(n : ℝ)/(Real.log n+969/400) := by
  apply oppermann_bounds_of_interval_bound (by omega)
  intro x hx
  exact primeCounting_24225_to_26000 (le_trans (sq_nonneg _) hx)
    (by exact_mod_cast (show 50<n by omega)) (by exact_mod_cast hu)

end BrunTitchmarsh
