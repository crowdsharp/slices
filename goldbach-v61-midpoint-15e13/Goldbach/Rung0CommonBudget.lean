import Goldbach.Rung0SquareData

/-! A cardinality and small-prime correction bound for common divisors.
The six-prime overestimate avoids assuming a particular factorization of N. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting

def commonSmall : Finset ℕ := {11,13,17,19,23,29}

theorem prime_ge31_or_small {q : ℕ} (hp : q.Prime) (hq : 11 ≤ q) : q ∈ commonSmall ∨ 31 ≤ q := by
  by_cases h : 31 ≤ q
  · exact Or.inr h
  · left
    have hu : q ≤ 30 := by omega
    interval_cases q <;> norm_num [commonSmall] at hp ⊢

theorem six_prime_reciprocal_bound (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 11 ≤ q)
    (hc : Q.card ≤ 6) : (∑ q ∈ Q, 1/(q : ℝ)) ≤ (3573/10000 : ℝ) := by
  classical
  let g := fun q : ℕ => 1/(q : ℝ)-1/31
  have hg : ∀ q ∈ commonSmall, 0 ≤ g q := by
    intro q hq
    simp only [commonSmall,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [g]
  have hp : (∑ q ∈ Q, 1/(q : ℝ)) ≤
      (Q.card : ℝ)/31+(∑ q ∈ Q, if q ∈ commonSmall then g q else 0) := by
    have hpoint : ∀ q ∈ Q, (1 : ℝ)/q ≤ 1/31+(if q ∈ commonSmall then g q else 0) := by
      intro q hq
      by_cases hs : q ∈ commonSmall
      · simp only [if_pos hs,g]
        linarith
      · have hu := (prime_ge31_or_small (hQ q hq).1 (hQ q hq).2).resolve_left hs
        simp only [if_neg hs,add_zero]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hu)
    have h := Finset.sum_le_sum hpoint
    simpa only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul] using h
  have hs : (∑ q ∈ Q, if q ∈ commonSmall then g q else 0) ≤ ∑ q ∈ commonSmall, g q := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact (Finset.mem_filter.mp hq).2
    · intro q hq _
      exact hg q hq
  have hn : (Q.card : ℝ) ≤ 6 := by exact_mod_cast hc
  have he : (6 : ℝ)/31+(∑ q ∈ commonSmall, g q) ≤ 3573/10000 := by norm_num [commonSmall,g]
  linarith

theorem common_card_le_six {N : ℕ} (hN : 0 < N) (hupper : N ≤ 3240000) (c : ℕ) :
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

theorem common_reciprocal_bound {N : ℕ} (hN : 0 < N) (hupper : N ≤ 3240000) (c : ℕ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, 1/(q : ℝ)) ≤ (3573/10000 : ℝ) :=
  six_prime_reciprocal_bound _
    (fun _q hq => ⟨(mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c primes.toFinset hq)).2.1,
      deletion_prime_ge_eleven (commonPrimeWindow_subset N c primes.toFinset hq)⟩)
    (common_card_le_six hN hupper c)

theorem common_budget_normalized (N c L : ℕ) (hN : 0 < N) (hupper : N ≤ 3240000)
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

end Rung0
end LogGridDP
end Goldbach
