import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Squarefree

open Classical

namespace SharpBounds

/-- Count of Constructible Odd Regular n-Gons in 3 ≤ n ≤ 100 (Squarefree Fermat-Prime Products, = 6) (`|{3 <= n <= 100 odd : Squarefree(n) and forall p | n prime, exists k, p = 2^(2^k) + 1}| >= C  (4 -> 6)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 100).filter (fun n => n % 2 = 1 ∧ Squarefree n ∧ ∀ p ∈ (Finset.Icc 3 n).filter (fun p => Nat.Prime p ∧ p ∣ n), ∃ k ∈ Finset.Icc 0 4, p = 2 ^ (2 ^ k) + 1)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private def members : Finset ℕ := ({3, 5, 15, 17, 51, 85} : Finset ℕ)

private theorem good {n : ℕ} (hn : n ∈ members) :
    n%2 = 1 ∧ Squarefree n ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ n → ∃ k : ℕ, k < 5 ∧ p = 2^(2^k)+1 := by
  simp only [members, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨by norm_num, (Nat.squarefree_mul (by decide : Nat.Coprime 3 17)).2 ⟨(show Nat.Prime 3 by norm_num).squarefree,(show Nat.Prime 17 by norm_num).squarefree⟩, ?_⟩
    intro p hp hd
    rcases hp.dvd_mul.mp (show p ∣ 3*17 from hd) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).1 h
      subst p
      exact ⟨0,by norm_num,by norm_num⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).1 h
      subst p
      exact ⟨2,by norm_num,by norm_num⟩
  · refine ⟨by norm_num, (Nat.squarefree_mul (by decide : Nat.Coprime 5 17)).2 ⟨(show Nat.Prime 5 by norm_num).squarefree,(show Nat.Prime 17 by norm_num).squarefree⟩, ?_⟩
    intro p hp hd
    rcases hp.dvd_mul.mp (show p ∣ 5*17 from hd) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).1 h
      subst p
      exact ⟨1,by norm_num,by norm_num⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).1 h
      subst p
      exact ⟨2,by norm_num,by norm_num⟩

theorem target_bound : target_pred (6) := by
  unfold target_pred
  have hs : members ⊆ ((Finset.Icc 3 100).filter (fun n => n % 2 = 1 ∧ Squarefree n ∧
      ∀ p ∈ (Finset.Icc 3 n).filter (fun p => Nat.Prime p ∧ p ∣ n),
        ∃ k ∈ Finset.Icc 0 4, p = 2^(2^k)+1)) := by
    intro n hn
    refine Finset.mem_filter.mpr ⟨?_,(good hn).1,(good hn).2.1,?_⟩
    · simp only [members,Finset.mem_insert,Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro p hp
      obtain ⟨_,hP,hD⟩ := Finset.mem_filter.mp hp
      obtain ⟨k,hk,he⟩ := (good hn).2.2 p hP hD
      exact ⟨k,Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,he⟩
  have h : members.card = 6 := by decide
  have hc := Finset.card_le_card hs
  rw [h] at hc
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
