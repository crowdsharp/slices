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

theorem primeInterval_card_24225_all_lengths {x y : ℝ} (hx : 0 ≤ x)
    (hy : 50 < y) :
    ((primeInterval x y).card : ℝ) < 2*y/(Real.log y+969/400) := by
  rw [primeInterval_card_eq_primeCounting_sub hx (by linarith)]
  exact primeCounting_24225_all_lengths hx hy

end BrunTitchmarsh
