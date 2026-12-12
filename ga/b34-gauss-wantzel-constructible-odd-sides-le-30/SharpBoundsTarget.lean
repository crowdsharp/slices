import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Squarefree

open Classical

namespace SharpBounds

/-- Count of Odd n ∈ [3, 30] for Which a Regular n-gon Is Straightedge-and-Compass Constructible (Squarefree Fermat Products) (`#{3 <= n <= 30 odd : Squarefree n and forall p | n, exists k, p = 2^(2^k) + 1} = C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 3 30).filter (fun n => n % 2 = 1 ∧ Squarefree n ∧ ∀ p ∈ n.primeFactors, ∃ k ∈ Finset.range 5, p = 2 ^ (2 ^ k) + 1)).card : ℝ) = C

end SharpBounds

namespace SharpBounds

private def members : Finset ℕ := ({3, 5, 15, 17} : Finset ℕ)

private theorem good {n : ℕ} (hn : n ∈ members) :
    n%2 = 1 ∧ Squarefree n ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ n → ∃ k : ℕ, k < 5 ∧ p = 2^(2^k)+1 := by
  simp only [members, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, (show Nat.Prime 3 by norm_num).squarefree, ?_⟩
    intro p hp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1 hd
    subst p
    exact ⟨0,by norm_num,by norm_num⟩
  · refine ⟨by norm_num, (show Nat.Prime 5 by norm_num).squarefree, ?_⟩
    intro p hp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1 hd
    subst p
    exact ⟨1,by norm_num,by norm_num⟩
  · refine ⟨by norm_num, (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).2 ⟨(show Nat.Prime 3 by norm_num).squarefree,(show Nat.Prime 5 by norm_num).squarefree⟩, ?_⟩
    intro p hp hd
    rcases hp.dvd_mul.mp (show p ∣ 3*5 from hd) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1 h
      subst p
      exact ⟨0,by norm_num,by norm_num⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1 h
      subst p
      exact ⟨1,by norm_num,by norm_num⟩
  · refine ⟨by norm_num, (show Nat.Prime 17 by norm_num).squarefree, ?_⟩
    intro p hp hd
    have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).1 hd
    subst p
    exact ⟨2,by norm_num,by norm_num⟩

theorem target_bound : target_pred (4) := by
  unfold target_pred
  have hc : ((Finset.Icc 3 30).filter (fun n => n % 2 = 1 ∧ Squarefree n ∧
      ∀ p ∈ n.primeFactors, ∃ k ∈ Finset.range 5, p = 2^(2^k)+1)) = members := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,hOdd,hSq,hAll⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      interval_cases n
      · simp [members]
      · norm_num at hOdd
      · simp [members]
      · norm_num at hOdd
      · have hp : 7 ∈ Nat.primeFactors 7 := by
          rw [Nat.mem_primeFactors]
          norm_num
        obtain ⟨k,hk,he⟩ := hAll 7 hp
        have hk' := Finset.mem_range.mp hk
        interval_cases k <;> norm_num at he
      · norm_num at hOdd
      · exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hSq 3 (by norm_num) (by norm_num))
      · norm_num at hOdd
      · have hp : 11 ∈ Nat.primeFactors 11 := by
          rw [Nat.mem_primeFactors]
          norm_num
        obtain ⟨k,hk,he⟩ := hAll 11 hp
        have hk' := Finset.mem_range.mp hk
        interval_cases k <;> norm_num at he
      · norm_num at hOdd
      · have hp : 13 ∈ Nat.primeFactors 13 := by
          rw [Nat.mem_primeFactors]
          norm_num
        obtain ⟨k,hk,he⟩ := hAll 13 hp
        have hk' := Finset.mem_range.mp hk
        interval_cases k <;> norm_num at he
      · norm_num at hOdd
      · simp [members]
      · norm_num at hOdd
      · simp [members]
      · norm_num at hOdd
      · have hp : 19 ∈ Nat.primeFactors 19 := by
          rw [Nat.mem_primeFactors]
          norm_num
        obtain ⟨k,hk,he⟩ := hAll 19 hp
        have hk' := Finset.mem_range.mp hk
        interval_cases k <;> norm_num at he
      · norm_num at hOdd
      · have hp : 7 ∈ Nat.primeFactors 21 := by
          rw [Nat.mem_primeFactors]
          norm_num
        obtain ⟨k,hk,he⟩ := hAll 7 hp
        have hk' := Finset.mem_range.mp hk
        interval_cases k <;> norm_num at he
      · norm_num at hOdd
      · have hp : 23 ∈ Nat.primeFactors 23 := by
          rw [Nat.mem_primeFactors]
          norm_num
        obtain ⟨k,hk,he⟩ := hAll 23 hp
        have hk' := Finset.mem_range.mp hk
        interval_cases k <;> norm_num at he
      · norm_num at hOdd
      · exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hSq 5 (by norm_num) (by norm_num))
      · norm_num at hOdd
      · exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hSq 3 (by norm_num) (by norm_num))
      · norm_num at hOdd
      · have hp : 29 ∈ Nat.primeFactors 29 := by
          rw [Nat.mem_primeFactors]
          norm_num
        obtain ⟨k,hk,he⟩ := hAll 29 hp
        have hk' := Finset.mem_range.mp hk
        interval_cases k <;> norm_num at he
      · norm_num at hOdd
    · intro hn
      refine Finset.mem_filter.mpr ⟨?_,(good hn).1,(good hn).2.1,?_⟩
      · simp only [members,Finset.mem_insert,Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> norm_num
      · intro p hp
        obtain ⟨hP,hD,_⟩ := Nat.mem_primeFactors.mp hp
        obtain ⟨k,hk,he⟩ := (good hn).2.2 p hP hD
        exact ⟨k,Finset.mem_range.mpr hk,he⟩
  rw [hc]
  have h : members.card = 4 := by decide
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
