import Goldbach.HundredBSquareTail
import Goldbach.HundredBCommon

/-! Product-square deletion cost through one hundred billion. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting

theorem common_budget_normalized (N c L : ℕ) (hN : 0 < N) (hupper : N ≤ 100000000000)
    (hL : 3333000000 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (1631/10000 : ℝ) := by
  rw [Finset.sum_div]
  have h := Finset.sum_le_sum (s := commonPrimeWindow N c primes.toFinset) (fun q hq =>
    linear_cost N L q 1 hL
      (by have := deletion_prime_ge_twentynine (commonPrimeWindow_subset N c primes.toFinset hq); omega) (W q))
  simp only [pow_one,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  have hr := common_reciprocal_bound hN hupper c
  have hc : ((commonPrimeWindow N c primes.toFinset).card : ℝ) ≤ 6 := by
    exact_mod_cast common_card_le_six hN hupper c
  linarith


theorem square_budget_normalized (N L : ℕ) (hmax : N ≤ 100000000000) (hL : 3333000000 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
      2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (232/10000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  have hsub : Q ⊆ squareCover := fun q hq => square_window_subset hmax (Finset.mem_filter.mp hq).1
  have hsum : (∑ q ∈ Q, 2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ ∑ q ∈ Q, squareEnvelope q := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro q hq
    exact square_cost_normalized N L q hL
      (mem_deletionPrimeWindow.mp (squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1)).2.1.pos (W q)
  exact (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => squareEnvelope_nonneg q))).trans mixed_square_cover_sum

theorem localized_product_budget_normalized (N c L : ℕ) (hN : 0 < N) (hmax : N ≤ 100000000000)
    (hL : 3333000000 ≤ L) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (1863/10000 : ℝ) := by
  rw [localizedProductBudget,add_div]
  have hs := square_budget_normalized N L hmax hL Ws
  have hc := common_budget_normalized N c L hN hmax hL Wc
  linarith

theorem phase_product_budget_normalized (N c r L : ℕ) (hN : 0 < N) (hmax : N ≤ 100000000000)
    (hL : 3333000000 ≤ L) (Ws Wc : ℕ → ℝ) :
    phaseProductBudget N c 6 r primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (1863/10000 : ℝ) :=
  (div_le_div_of_nonneg_right (phaseProductBudget_le_previous N c 6 r L primes.toFinset Ws Wc)
    (core_denominator_pos N L (by omega)).le).trans
      (localized_product_budget_normalized N c L hN hmax hL Ws Wc)

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
