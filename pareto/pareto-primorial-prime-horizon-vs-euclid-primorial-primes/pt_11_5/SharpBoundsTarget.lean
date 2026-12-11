import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Prime Horizon B vs. Certified Euclid Primorial Primes p# + 1 (p ≤ B) (`pareto-primorial-prime-horizon-vs-euclid-primorial-primes`):
    2D prime cutoff B ∈ {5, 11, 31} vs. certified count of primes p ≤ B with p# + 1 prime. -/
def primorialUpTo (B : ℕ) : ℕ := ((Finset.Icc 2 B).filter Nat.Prime).prod id

def euclidPrimorialCount (B : ℕ) : ℕ :=
  ((Finset.Icc 2 B).filter (fun p => Nat.Prime p ∧ Nat.Prime (primorialUpTo p + 1))).card

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 3 ≤ y ∧
  ((5 ≤ x ∧ y ≤ (euclidPrimorialCount 5 : ℝ)) ∨
   (11 ≤ x ∧ y ≤ (euclidPrimorialCount 11 : ℝ)) ∨
   (31 ≤ x ∧ y ≤ (euclidPrimorialCount 31 : ℝ)))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem primeProd2 : primorialUpTo 2 = 2 := by
  unfold primorialUpTo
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

private theorem primeProd3 : primorialUpTo 3 = 6 := by
  unfold primorialUpTo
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

private theorem primeProd5 : primorialUpTo 5 = 30 := by
  unfold primorialUpTo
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

private theorem primeProd7 : primorialUpTo 7 = 210 := by
  unfold primorialUpTo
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

private theorem primeProd11 : primorialUpTo 11 = 2310 := by
  unfold primorialUpTo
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

theorem target_point : pareto_pred (11) (5) := by
  refine ⟨by norm_num, by norm_num, Or.inr (Or.inl ⟨le_rfl, ?_⟩)⟩
  let S : Finset ℕ := {2,3,5,7,11}
  have hc : S.card = 5 := by decide
  have h : 5 ≤ euclidPrimorialCount 11 := by
    unfold euclidPrimorialCount
    refine hc.ge.trans (Finset.card_le_card ?_)
    intro n hn
    simp [S] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc, primeProd2, primeProd3, primeProd5, primeProd7, primeProd11]
  exact_mod_cast h
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
