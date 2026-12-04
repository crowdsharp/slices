import Goldbach.Rung1SquareBudget
import Goldbach.CommonFiveBound

/-! All square and common-factor deletions on the second-stage domain. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung1
namespace Budget
open FixedPoint ArithmeticSupports SelbergCounting ProductCRT LogGridDP LogGridDP.Rung0
theorem common_budget_normalized (N c L : ℕ) (hN : 0 < N) (hupper : N ≤ 10000000)
    (hL : 263520 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (324/1000 : ℝ) := by
  rw [Finset.sum_div]
  have h := Finset.sum_le_sum (s := commonPrimeWindow N c primes.toFinset) (fun q hq =>
    linear_cost N L q 1 hL
      (by have := deletion_prime_ge_eleven (commonPrimeWindow_subset N c primes.toFinset hq); omega) (W q))
  simp only [pow_one,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  have hr := ThirtyMillion.common_reciprocal_bound hN (by omega) c
  have hc : ((commonPrimeWindow N c primes.toFinset).card : ℝ) ≤ 5 := by
    exact_mod_cast ThirtyMillion.common_card_le_five hN (by omega) c
  linarith


theorem square_budget_normalized (N L : ℕ) (hmax : N ≤ 10000000) (hL : 263520 ≤ L) (W : ℕ → ℝ) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
      2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (77/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  have hsub : Q ⊆ TenMillion.squareSet := fun q hq => TenMillion.square_window_subset hmax (Finset.mem_filter.mp hq).1
  have hsum : (∑ q ∈ Q, 2*cappedPrimePowerBound N primes.toFinset L q 2 (W q))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ ∑ q ∈ Q, mixedSquareCost q := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro q hq
    have h := mul_le_mul_of_nonneg_left
      (combined_cost N L q 2 hL (TenMillion.mem_squareSet.mp (hsub hq)).2.2.pos (W q)) (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1
    ring
  exact (hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => by unfold mixedSquareCost; positivity))).trans mixed_square_sum

theorem localized_product_budget_normalized (N c L : ℕ) (hN : 0 < N) (hmax : N ≤ 10000000)
    (hL : 263520 ≤ L) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (401/1000 : ℝ) := by
  rw [localizedProductBudget,add_div]
  have hs := square_budget_normalized N L hmax hL Ws
  have hc := common_budget_normalized N c L hN hmax (by omega) Wc
  linarith

theorem phase_product_budget_normalized (N c r L : ℕ) (hN : 0 < N) (hmax : N ≤ 10000000)
    (hL : 263520 ≤ L) (Ws Wc : ℕ → ℝ) :
    phaseProductBudget N c 6 r primes.toFinset L Ws Wc/((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (401/1000 : ℝ) :=
  (div_le_div_of_nonneg_right (phaseProductBudget_le_previous N c 6 r L primes.toFinset Ws Wc)
    (core_denominator_pos N L (by omega)).le).trans
      (localized_product_budget_normalized N c L hN hmax hL Ws Wc)

theorem actual_product_penalty_normalized (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 10000000)
    (hc : c=1 ∨ c=2) (hL : 263520 ≤ L)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r)) :
    (∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad N c 6 r),
      productSquarePenalty (deletionPrimeWindow N primes.toFinset) (6*t+r) (N-c*(6*t+r)))/
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (401/1000 : ℝ) := by
  have hP : ∀ p ∈ primes.toFinset, p.Prime ∧ 5 ≤ p := by simpa using primes_valid
  have hQ : ∀ p ∈ deletionPrimeWindow N primes.toFinset, p.Prime ∧ 5 ≤ p :=
    fun p hp => ⟨(mem_deletionPrimeWindow.mp hp).2.1,(mem_deletionPrimeWindow.mp hp).2.2.1⟩
  have hcp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c.Coprime p := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left p
    · exact two_coprime_prime_of_ge_five hp h5
  have h := phase_product_penalty_sum_bound N c 6 r L (by rcases hc with rfl | rfl <;> omega)
    hP (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    (fun p hp => hcp (hQ p hp).1 (hQ p hp).2)
    (fun p hp => six_coprime_prime (hQ p hp).1 (hQ p hp).2)
    (fun p hp => hcp (hP p hp).1 (hP p hp).2) wheel_coprime_six hw ha hb
  exact (div_le_div_of_nonneg_right h (core_denominator_pos N L (by omega)).le).trans
    (phase_product_budget_normalized N c r L hN hupper hL (fun _ => 1) (fun _ => 1))

end Budget
end Rung1
end SourcePower
end Goldbach
