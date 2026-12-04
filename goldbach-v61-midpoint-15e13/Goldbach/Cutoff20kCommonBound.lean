import Goldbach.Cutoff20kCosts

/-! Distinct-prime product and reciprocal bounds beyond the crude 29^card
estimate. The finite completion certificate checks all 64 small subsets. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
open ArithmeticSupports SelbergCounting

def commonSmall : Finset ℕ := {29,31,37,41,43,47}

theorem prime_ge53_or_small {q : ℕ} (hp : q.Prime) (hq : 29 ≤ q) : q ∈ commonSmall ∨ 53 ≤ q := by
  by_cases h : 53 ≤ q
  · exact Or.inr h
  · left
    have hu : q ≤ 52 := by omega
    interval_cases q <;> norm_num [commonSmall] at hp ⊢

theorem small_completion_certificate :
    ∀ T ∈ commonSmall.powerset, 146078888479 ≤ (∏ p ∈ T, p)*53^(7-T.card) := by decide +kernel

theorem seven_prime_product_lower (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 29 ≤ q)
    (hc : 7 ≤ Q.card) : 146078888479 ≤ ∏ q ∈ Q, q := by
  classical
  let T := Q ∩ commonSmall
  have htQ : T ⊆ Q := Finset.inter_subset_left
  have htS : T ⊆ commonSmall := Finset.inter_subset_right
  have hsmall := small_completion_certificate T (Finset.mem_powerset.mpr htS)
  have hlarge : ∀ q ∈ Q \ T, 53 ≤ q := by
    intro q hq
    have h := Finset.mem_sdiff.mp hq
    have hn : q ∉ commonSmall := by
      intro hs
      exact h.2 (Finset.mem_inter.mpr ⟨h.1,hs⟩)
    exact (prime_ge53_or_small (hQ q h.1).1 (hQ q h.1).2).resolve_left hn
  have hcard := Finset.card_sdiff htQ
  have hpow := Nat.pow_le_pow_right (by norm_num : 0 < (53 : ℕ))
    (show 7-T.card ≤ (Q \ T).card by omega)
  have hp := Finset.pow_card_le_prod (Q \ T) id 53 hlarge
  calc
    146078888479 ≤ (∏ p ∈ T, p)*53^(7-T.card) := hsmall
    _ ≤ (∏ p ∈ T, p)*(∏ q ∈ Q \ T, q) := Nat.mul_le_mul_left _ (hpow.trans hp)
    _ = ∏ q ∈ Q, q := by rw [mul_comm,Finset.prod_sdiff htQ]

theorem prime_divisor_card_le_six (Q : Finset ℕ) {N : ℕ} (hN : 0 < N) (hmax : N < 146078888479)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 29 ≤ q) (hd : ∀ q ∈ Q, q ∣ N) : Q.card ≤ 6 := by
  have hp := Nat.le_of_dvd hN (prime_divisor_product_dvd Q hN (fun q hq => (hQ q hq).1) hd)
  by_contra hn
  have hl := seven_prime_product_lower Q hQ (by omega)
  omega

theorem common_card_le_six {N : ℕ} (hN : 0 < N) (hmax : N ≤ 40000000000) (c : ℕ) :
    (commonPrimeWindow N c primes.toFinset).card ≤ 6 := by
  apply prime_divisor_card_le_six _ hN (by omega)
  · intro q hq
    exact ⟨(mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c primes.toFinset hq)).2.1,
      deletion_prime_ge_twentynine (commonPrimeWindow_subset N c primes.toFinset hq)⟩
  · intro q hq
    exact (mem_commonPrimeWindow.mp hq).2.1

theorem six_prime_reciprocal_bound (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 29 ≤ q)
    (hc : Q.card ≤ 6) : (∑ q ∈ Q, 1/(q : ℝ)) ≤ (163/1000 : ℝ) := by
  classical
  let g := fun q : ℕ => 1/(q : ℝ)-1/53
  have hg : ∀ q ∈ commonSmall, 0 ≤ g q := by
    intro q hq
    simp only [commonSmall,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [g]
  have hp : (∑ q ∈ Q, 1/(q : ℝ)) ≤
      (Q.card : ℝ)/53+(∑ q ∈ Q, if q ∈ commonSmall then g q else 0) := by
    have hpoint : ∀ q ∈ Q, (1 : ℝ)/q ≤ 1/53+(if q ∈ commonSmall then g q else 0) := by
      intro q hq
      by_cases hs : q ∈ commonSmall
      · simp only [if_pos hs,g]
        linarith
      · have hu := (prime_ge53_or_small (hQ q hq).1 (hQ q hq).2).resolve_left hs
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
  have he : (6 : ℝ)/53+(∑ q ∈ commonSmall, g q) ≤ 163/1000 := by norm_num [commonSmall,g]
  linarith

theorem common_reciprocal_bound {N : ℕ} (hN : 0 < N) (hmax : N ≤ 40000000000) (c : ℕ) :
    (∑ q ∈ commonPrimeWindow N c primes.toFinset, 1/(q : ℝ)) ≤ (163/1000 : ℝ) :=
  six_prime_reciprocal_bound _
    (fun _q hq => ⟨(mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c primes.toFinset hq)).2.1,
      deletion_prime_ge_twentynine (commonPrimeWindow_subset N c primes.toFinset hq)⟩)
    (common_card_le_six hN hmax c)

end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
