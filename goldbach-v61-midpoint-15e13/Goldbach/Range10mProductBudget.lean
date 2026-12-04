import Goldbach.Range10mSquareData

/-! Product-square deletion cost through ten million. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace TenMillion
open ArithmeticSupports SelbergCounting

theorem common_card_le_six {N : ℕ} (hN : 0 < N) (hupper : N ≤ 10000000) (c : ℕ) :
    (commonPrimeWindow N c primes.toFinset).card ≤ 6 := by
  let Q := commonPrimeWindow N c primes.toFinset
  have hp := cutoff_pow_prime_divisor_card_le Q hN
    (fun q hq => (mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c primes.toFinset hq)).2.1)
    (fun q hq => (mem_commonPrimeWindow.mp hq).2.1)
    (fun q hq => deletion_prime_ge_eleven (commonPrimeWindow_subset N c primes.toFinset hq))
  by_contra hn
  have h7 : 7 ≤ Q.card := by dsimp [Q]; omega
  have hl := Nat.pow_le_pow_right (by norm_num : 0 < (11 : ℕ)) h7
  norm_num at hl
  omega

theorem common_reciprocal_bound {N : ℕ} (hN : 0 < N) (hupper : N ≤ 10000000) (c : ℕ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, 1/(q : ℝ)) ≤ (3573/10000 : ℝ) :=
  six_prime_reciprocal_bound _
    (fun _q hq => ⟨(mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c primes.toFinset hq)).2.1,
      deletion_prime_ge_eleven (commonPrimeWindow_subset N c primes.toFinset hq)⟩)
    (common_card_le_six hN hupper c)

theorem common_budget_normalized (N c L : ℕ) (hN : 0 < N) (hupper : N ≤ 10000000)
    (hL : 83331 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (359/1000 : ℝ) := by
  rw [Finset.sum_div]
  have h := Finset.sum_le_sum (s := commonPrimeWindow N c primes.toFinset) (fun q hq =>
    linear_deletion_cost N L q 1 hL
      (by have := deletion_prime_ge_eleven (commonPrimeWindow_subset N c primes.toFinset hq); omega) (W q))
  simp only [pow_one,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  have hr := common_reciprocal_bound hN hupper c
  have hc : ((commonPrimeWindow N c primes.toFinset).card : ℝ) ≤ 6 := by
    exact_mod_cast common_card_le_six hN hupper c
  linarith


theorem square_budget_normalized (N L : ℕ) (hmax : N ≤ 10000000) (hL : 269000 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
      2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (77/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  have hsub : Q ⊆ squareSet := fun q hq => square_window_subset hmax (Finset.mem_filter.mp hq).1
  have hsum : (∑ q ∈ Q, 2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ ∑ q ∈ Q, mixedSquareCost q := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro q hq
    have h := mul_le_mul_of_nonneg_left
      (combined_cost N L q 2 hL (mem_squareSet.mp (hsub hq)).2.2.pos (W q)) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    ring
  exact (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => by unfold mixedSquareCost; positivity))).trans mixed_square_sum

theorem localized_product_budget_normalized (N c L : ℕ) (hN : 0 < N) (hmax : N ≤ 10000000)
    (hL : 269000 ≤ L) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (109/250 : ℝ) := by
  rw [localizedProductBudget,add_div]
  have hs := square_budget_normalized N L hmax hL Ws
  have hc := common_budget_normalized N c L hN hmax (by omega) Wc
  linarith

theorem phase_product_budget_normalized (N c r L : ℕ) (hN : 0 < N) (hmax : N ≤ 10000000)
    (hL : 269000 ≤ L) (Ws Wc : ℕ → ℝ) :
    phaseProductBudget N c 6 r primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (109/250 : ℝ) :=
  (div_le_div_of_nonneg_right (phaseProductBudget_le_previous N c 6 r L primes.toFinset Ws Wc)
    (core_denominator_pos N L (by omega)).le).trans
      (localized_product_budget_normalized N c L hN hmax hL Ws Wc)

end TenMillion
end Rung0
end LogGridDP
end Goldbach
