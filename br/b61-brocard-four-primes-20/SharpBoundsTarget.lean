import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Brocard's conjecture check on `n ∈ {1, 2, 3, 4, 5}`: at least `C` primes between `p_n^2` and `p_{n+1}^2` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 5 →
    let a := (Nat.nth Nat.Prime n) ^ 2
    let b := (Nat.nth Nat.Prime (n + 1)) ^ 2
    C ≤ (((Finset.Ioo a b).filter Nat.Prime).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem count_start : Nat.count Nat.Prime 2 = 0 := by decide

private theorem prime_at_0 : Nat.nth Nat.Prime 0 = 2 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 2)
  rwa [count_start] at h

private theorem count_at_1 : Nat.count Nat.Prime 3 = 1 := by
  have h := Nat.count_add Nat.Prime 2 1
  rw [count_start,
    show Nat.count (fun k => Nat.Prime (2+k)) 1 = 1 by decide] at h
  exact h

private theorem prime_at_1 : Nat.nth Nat.Prime 1 = 3 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 3)
  rwa [count_at_1] at h

private theorem count_at_2 : Nat.count Nat.Prime 5 = 2 := by
  have h := Nat.count_add Nat.Prime 3 2
  rw [count_at_1,
    show Nat.count (fun k => Nat.Prime (3+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_2 : Nat.nth Nat.Prime 2 = 5 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 5)
  rwa [count_at_2] at h

private theorem count_at_3 : Nat.count Nat.Prime 7 = 3 := by
  have h := Nat.count_add Nat.Prime 5 2
  rw [count_at_2,
    show Nat.count (fun k => Nat.Prime (5+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 7)
  rwa [count_at_3] at h

private theorem count_at_4 : Nat.count Nat.Prime 11 = 4 := by
  have h := Nat.count_add Nat.Prime 7 4
  rw [count_at_3,
    show Nat.count (fun k => Nat.Prime (7+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 11)
  rwa [count_at_4] at h

private theorem count_at_5 : Nat.count Nat.Prime 13 = 5 := by
  have h := Nat.count_add Nat.Prime 11 2
  rw [count_at_4,
    show Nat.count (fun k => Nat.Prime (11+k)) 2 = 1 by decide] at h
  exact h

private theorem prime_at_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 13)
  rwa [count_at_5] at h

private theorem count_at_6 : Nat.count Nat.Prime 17 = 6 := by
  have h := Nat.count_add Nat.Prime 13 4
  rw [count_at_5,
    show Nat.count (fun k => Nat.Prime (13+k)) 4 = 1 by decide] at h
  exact h

private theorem prime_at_6 : Nat.nth Nat.Prime 6 = 17 := by
  have h := Nat.nth_count (by norm_num : Nat.Prime 17)
  rwa [count_at_6] at h

theorem target_bound : target_pred (5) := by
  intro n hn hmax
  dsimp only
  interval_cases n

  · rw [prime_at_1, prime_at_2]
    let witnesses : Finset ℕ := {11, 13, 17, 19, 23}
    have hs : witnesses ⊆ (Finset.Ioo 9 25).filter Nat.Prime := by
      intro p hp
      simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]
    have hcard : witnesses.card = 5 := by decide
    have h := Finset.card_le_card hs
    rw [hcard] at h
    norm_num only [show (3:ℕ)^2 = 9 by decide,
      show (5:ℕ)^2 = 25 by decide]
    exact_mod_cast h

  · rw [prime_at_2, prime_at_3]
    let witnesses : Finset ℕ := {29, 31, 37, 41, 43}
    have hs : witnesses ⊆ (Finset.Ioo 25 49).filter Nat.Prime := by
      intro p hp
      simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]
    have hcard : witnesses.card = 5 := by decide
    have h := Finset.card_le_card hs
    rw [hcard] at h
    norm_num only [show (5:ℕ)^2 = 25 by decide,
      show (7:ℕ)^2 = 49 by decide]
    exact_mod_cast h

  · rw [prime_at_3, prime_at_4]
    let witnesses : Finset ℕ := {53, 59, 61, 67, 71}
    have hs : witnesses ⊆ (Finset.Ioo 49 121).filter Nat.Prime := by
      intro p hp
      simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]
    have hcard : witnesses.card = 5 := by decide
    have h := Finset.card_le_card hs
    rw [hcard] at h
    norm_num only [show (7:ℕ)^2 = 49 by decide,
      show (11:ℕ)^2 = 121 by decide]
    exact_mod_cast h

  · rw [prime_at_4, prime_at_5]
    let witnesses : Finset ℕ := {127, 131, 137, 139, 149}
    have hs : witnesses ⊆ (Finset.Ioo 121 169).filter Nat.Prime := by
      intro p hp
      simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]
    have hcard : witnesses.card = 5 := by decide
    have h := Finset.card_le_card hs
    rw [hcard] at h
    norm_num only [show (11:ℕ)^2 = 121 by decide,
      show (13:ℕ)^2 = 169 by decide]
    exact_mod_cast h

  · rw [prime_at_5, prime_at_6]
    let witnesses : Finset ℕ := {173, 179, 181, 191, 193}
    have hs : witnesses ⊆ (Finset.Ioo 169 289).filter Nat.Prime := by
      intro p hp
      simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter,Finset.mem_Ioo]
    have hcard : witnesses.card = 5 := by decide
    have h := Finset.card_le_card hs
    rw [hcard] at h
    norm_num only [show (13:ℕ)^2 = 169 by decide,
      show (17:ℕ)^2 = 289 by decide]
    exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
