import BrunTitchmarsh.CoprimePrimeSegments
import BrunTitchmarsh.SparsePrimeTrial
import Mathlib.Data.Nat.GCD.BigOperators

/-! A complete small-prime product certifies larger primes by one gcd. -/
namespace BrunTitchmarsh

theorem coprime_small_prime_product_iff {B n : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 B ps) (hB : 1 ≤ B) (hn : B < n)
    (hbound : n < (B+1)^2) : n.Coprime ps.prod ↔ n.Prime := by
  rw [← sparsePrimeTrial_iff hc hbound]
  simp only [sparsePrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro h
    refine ⟨by omega, fun p hp => Or.inr ?_⟩
    have hprime := ((hc p).mp hp).1
    exact hprime.coprime_iff_not_dvd.mp ((Nat.coprime_list_prod_right_iff.mp h p hp).symm)
  · rintro ⟨_, ht⟩
    apply Nat.coprime_list_prod_right_iff.mpr
    intro p hp
    have hprime := ((hc p).mp hp).1
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    rcases ht p hp with h | h
    · have hle := ((hc p).mp hp).2.1
      omega
    · exact h

theorem extend_primes_by_coprime_covers {B W P : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 B ps) (hB : 1 ≤ B) (hBW : B ≤ W)
    (hW : W < (B+1)^2) (hP : ps.prod=P) :
    PrimeListCovers 1 W (ps ++ coprimePrimeSegment P (B+1) (W-B)) := by
  intro n
  simp only [List.mem_append,coprimePrimeSegment,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  constructor
  · rintro (hs | ⟨⟨hlo,hhi⟩,hcop⟩)
    · obtain ⟨hp,hle,hco⟩ := (hc n).mp hs
      exact ⟨hp,hle.trans hBW,hco⟩
    · have hnW : n ≤ W := by omega
      rw [← hP] at hcop
      exact ⟨(coprime_small_prime_product_iff hc hB (by omega) (hnW.trans_lt hW)).mp hcop,
        hnW,Nat.coprime_one_right _⟩
  · rintro ⟨hp,hnW,_⟩
    by_cases hnB : n ≤ B
    · exact Or.inl ((hc n).mpr ⟨hp,hnB,Nat.coprime_one_right _⟩)
    · right
      refine ⟨⟨by omega,by omega⟩,?_⟩
      rw [← hP]
      exact (coprime_small_prime_product_iff hc hB (by omega) (hnW.trans_lt hW)).mpr hp

theorem extend_primes_by_coprime_sorted {B W P : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 B ps) (hs : ps.Pairwise (· < ·)) :
    (ps ++ coprimePrimeSegment P (B+1) (W-B)).Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨hs,coprimePrimeSegment_sorted _ _ _,?_⟩
  intro a ha b hb
  have hle := ((hc a).mp ha).2.1
  have hlo := (List.mem_range'_1.mp (List.mem_filter.mp hb).1).1
  omega

end BrunTitchmarsh
