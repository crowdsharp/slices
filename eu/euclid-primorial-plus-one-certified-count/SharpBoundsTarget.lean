import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Primality

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Certified Count of Euclid Primorial Primes p# + 1 (C ≥ 6 Through p = 31) (`euclid-primorial-plus-one-certified-count`):
    Count of distinct primes p for which the Euclid number p# + 1 is kernel-verified prime. -/
def primorialP (B : ℕ) : ℕ := ((Finset.Icc 2 B).filter Nat.Prime).prod id

def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 24 ∧
  C ≤ ((((Finset.Icc 2 31).filter (fun p => Nat.Prime p ∧ Nat.Prime (primorialP p + 1)))).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem primeProd2 : primorialP 2 = 2 := by
  unfold primorialP
  have h : ((Finset.Icc 2 2).filter Nat.Prime) = {2} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 2
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd3 : primorialP 3 = 6 := by
  unfold primorialP
  have h : ((Finset.Icc 2 3).filter Nat.Prime) = {2, 3} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 3
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd5 : primorialP 5 = 30 := by
  unfold primorialP
  have h : ((Finset.Icc 2 5).filter Nat.Prime) = {2, 3, 5} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 5
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd7 : primorialP 7 = 210 := by
  unfold primorialP
  have h : ((Finset.Icc 2 7).filter Nat.Prime) = {2, 3, 5, 7} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 7
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd11 : primorialP 11 = 2310 := by
  unfold primorialP
  have h : ((Finset.Icc 2 11).filter Nat.Prime) = {2, 3, 5, 7, 11} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 11
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd13 : primorialP 13 = 30030 := by
  unfold primorialP
  have h : ((Finset.Icc 2 13).filter Nat.Prime) = {2, 3, 5, 7, 11, 13} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 13
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd17 : primorialP 17 = 510510 := by
  unfold primorialP
  have h : ((Finset.Icc 2 17).filter Nat.Prime) = {2, 3, 5, 7, 11, 13, 17} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 17
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd19 : primorialP 19 = 9699690 := by
  unfold primorialP
  have h : ((Finset.Icc 2 19).filter Nat.Prime) = {2, 3, 5, 7, 11, 13, 17, 19} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 19
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd23 : primorialP 23 = 223092870 := by
  unfold primorialP
  have h : ((Finset.Icc 2 23).filter Nat.Prime) = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 23
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd29 : primorialP 29 = 6469693230 := by
  unfold primorialP
  have h : ((Finset.Icc 2 29).filter Nat.Prime) = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 29
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeProd31 : primorialP 31 = 200560490130 := by
  unfold primorialP
  have h : ((Finset.Icc 2 31).filter Nat.Prime) = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    by_cases hq : 2 ≤ q ∧ q ≤ 31
    · obtain ⟨lo,hi⟩ := hq
      interval_cases q <;> norm_num
    · simp [hq]
      omega
  rw [h]
  decide

private theorem primeNext : Nat.Prime 200560490131 := by
  primality (cert := .witnesses [.lucas { root := 34, primeFactors := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] }])

theorem target_bound : target_prop (6) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  let S : Finset ℕ := {2,3,5,7,11,31}
  have hc : S.card = 6 := by decide
  have h : 6 ≤ ((Finset.Icc 2 31).filter (fun p => Nat.Prime p ∧ Nat.Prime (primorialP p + 1))).card := by
    refine hc.ge.trans (Finset.card_le_card ?_)
    intro n hn
    simp [S] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc, primeProd2, primeProd3, primeProd5, primeProd7, primeProd11, primeProd31, primeNext]
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
