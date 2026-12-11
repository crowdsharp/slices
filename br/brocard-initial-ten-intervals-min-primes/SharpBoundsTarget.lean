import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Minimum Prime Count Across the First 10 Odd-Prime Square Intervals (3²..37², Exact Minimum = 5) (`brocard-initial-ten-intervals-min-primes`):
    Exact minimum number of primes (5) inside (p², q²) across the first 10 consecutive odd prime pairs. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 5 ∧
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ p → p < q → q ≤ 37 →
    (∀ m : ℕ, p < m → m < q → ¬ Nat.Prime m) →
    C ≤ (((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem smallPrime (p : ℕ) (hp : p.Prime) (hl : 3 ≤ p) (hu : p ≤ 37) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
  interval_cases p <;> norm_num at *

private theorem brocard_3_5 : 5 ≤ ((Finset.Ioo (3 ^ 2) (5 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {11, 13, 17, 19, 23}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_5_7 : 5 ≤ ((Finset.Ioo (5 ^ 2) (7 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {29, 31, 37, 41, 43}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_7_11 : 5 ≤ ((Finset.Ioo (7 ^ 2) (11 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {53, 59, 61, 67, 71}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_11_13 : 5 ≤ ((Finset.Ioo (11 ^ 2) (13 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {127, 131, 137, 139, 149}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_13_17 : 5 ≤ ((Finset.Ioo (13 ^ 2) (17 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {173, 179, 181, 191, 193}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_17_19 : 5 ≤ ((Finset.Ioo (17 ^ 2) (19 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {293, 307, 311, 313, 317}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_19_23 : 5 ≤ ((Finset.Ioo (19 ^ 2) (23 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {367, 373, 379, 383, 389}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_23_29 : 5 ≤ ((Finset.Ioo (23 ^ 2) (29 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {541, 547, 557, 563, 569}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_29_31 : 5 ≤ ((Finset.Ioo (29 ^ 2) (31 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {853, 857, 859, 863, 877}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem brocard_31_37 : 5 ≤ ((Finset.Ioo (31 ^ 2) (37 ^ 2)).filter Nat.Prime).card := by
  let S : Finset ℕ := {967, 971, 977, 983, 991}
  have count : S.card = 5 := by decide
  refine count.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem target_bound : target_prop (5) := by
  refine ⟨le_rfl, ?_⟩
  intro p q pp pq hp hpq hq gap
  have pList := smallPrime p pp hp (by omega)
  have qList := smallPrime q pq (by omega) hq
  rcases pList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have up : q ≤ 5 := by
      by_contra bad
      exact gap 5 (by omega) (by omega) (by norm_num)
    have eq : q = 5 := by omega
    subst q
    exact_mod_cast brocard_3_5
  · have up : q ≤ 7 := by
      by_contra bad
      exact gap 7 (by omega) (by omega) (by norm_num)
    have eq : q = 7 := by omega
    subst q
    exact_mod_cast brocard_5_7
  · have up : q ≤ 11 := by
      by_contra bad
      exact gap 11 (by omega) (by omega) (by norm_num)
    have eq : q = 11 := by omega
    subst q
    exact_mod_cast brocard_7_11
  · have up : q ≤ 13 := by
      by_contra bad
      exact gap 13 (by omega) (by omega) (by norm_num)
    have eq : q = 13 := by omega
    subst q
    exact_mod_cast brocard_11_13
  · have up : q ≤ 17 := by
      by_contra bad
      exact gap 17 (by omega) (by omega) (by norm_num)
    have eq : q = 17 := by omega
    subst q
    exact_mod_cast brocard_13_17
  · have up : q ≤ 19 := by
      by_contra bad
      exact gap 19 (by omega) (by omega) (by norm_num)
    have eq : q = 19 := by omega
    subst q
    exact_mod_cast brocard_17_19
  · have up : q ≤ 23 := by
      by_contra bad
      exact gap 23 (by omega) (by omega) (by norm_num)
    have eq : q = 23 := by omega
    subst q
    exact_mod_cast brocard_19_23
  · have up : q ≤ 29 := by
      by_contra bad
      exact gap 29 (by omega) (by omega) (by norm_num)
    have eq : q = 29 := by omega
    subst q
    exact_mod_cast brocard_23_29
  · have up : q ≤ 31 := by
      by_contra bad
      exact gap 31 (by omega) (by omega) (by norm_num)
    have eq : q = 31 := by omega
    subst q
    exact_mod_cast brocard_29_31
  · have up : q ≤ 37 := by
      by_contra bad
      exact gap 37 (by omega) (by omega) (by norm_num)
    have eq : q = 37 := by omega
    subst q
    exact_mod_cast brocard_31_37
  · omega
end SharpBounds

#print axioms SharpBounds.target_bound
