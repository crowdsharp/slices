import Erdos688CoveringDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace Erdos688CoveringDag.GreedySieveComplementProductCoveringAdapter

open Erdos688CoveringDag.Specs

private def survivors (S P : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun m => ∀ p ∈ P, m % p ≠ a p % p

private theorem exists_residue_sieving (S : Finset ℕ) (p : ℕ) (hp : 2 ≤ p) :
    ∃ r : ℕ, r < p ∧ ((S.filter fun m => m % p ≠ r).card : ℝ) ≤
      (S.card : ℝ) * (1 - 1 / (p : ℝ)) := by
  let hit (r : ℕ) := S.filter fun m => m % p = r
  have hpPos : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hpPos
  have hcount : S.card = ∑ r ∈ Finset.range p, (hit r).card :=
    Finset.card_eq_sum_card_fiberwise fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hpPos)
  obtain ⟨r, hr, hlarge⟩ : ∃ r ∈ Finset.range p, S.card ≤ p * (hit r).card := by
    by_contra! h
    have hsum := Finset.sum_lt_sum (s := Finset.range p)
      (f := fun r => p * (hit r).card) (g := fun _ => S.card)
      (fun r hr => (h r hr).le) ⟨0, Finset.mem_range.mpr hpPos, h 0 (Finset.mem_range.mpr hpPos)⟩
    rw [← Finset.mul_sum, ← hcount] at hsum
    simpa using hsum
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  have hlarge' : (S.card : ℝ) ≤ (p : ℝ) * ((hit r).card : ℝ) := by exact_mod_cast hlarge
  have havg : (S.card : ℝ) / (p : ℝ) ≤ ((hit r).card : ℝ) :=
    (div_le_iff₀ hpr).mpr (by simpa only [mul_comm] using hlarge')
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun m => m % p = r)
  have hsplit' :
      ((hit r).card : ℝ) + ((S.filter fun m => m % p ≠ r).card : ℝ) = S.card := by
    exact_mod_cast hsplit
  rw [mul_sub, mul_one, mul_one_div]
  linarith only [havg, hsplit']

private theorem finite_covering_estimate (P : Finset ℕ) (hp : ∀ p ∈ P, 2 ≤ p)
    (S : Finset ℕ) :
    ∃ a : ℕ → ℕ, ((survivors S P a).card : ℝ) ≤
      (S.card : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty => exact ⟨fun _ => 0, by simp [survivors]⟩
  | @insert p P hnot ih =>
    have hp2 := hp p (Finset.mem_insert_self _ _)
    obtain ⟨r, hr, hsmall⟩ := exists_residue_sieving S p hp2
    let S' := S.filter fun m => m % p ≠ r
    obtain ⟨a, ha⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq)) S'
    let a' := Function.update a p r
    refine ⟨a', ?_⟩
    have hsub : survivors S (insert p P) a' ⊆ survivors S' P a := by
      intro m hm
      obtain ⟨hmS, hmR⟩ := Finset.mem_filter.mp hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hmS, ?_⟩, ?_⟩
      · simpa [a', Nat.mod_eq_of_lt hr] using hmR p (Finset.mem_insert_self _ _)
      · intro q hq
        have hne : q ≠ p := fun h => hnot (h ▸ hq)
        simpa [a', Function.update_of_ne hne] using hmR q (Finset.mem_insert_of_mem hq)
    have hcoef : 0 ≤ ∏ q ∈ P, (1 - 1 / (q : ℝ)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 := hp q (Finset.mem_insert_of_mem hq)
      have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      apply sub_nonneg.mpr
      exact (div_le_one₀ (by linarith : (0 : ℝ) < q)).mpr (by linarith)
    rw [Finset.prod_insert hnot, ← mul_assoc]
    have hc : ((survivors S (insert p P) a').card : ℝ) ≤ (survivors S' P a).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (ha.trans (mul_le_mul_of_nonneg_right hsmall hcoef))

theorem greedy_sieve_erdos688_ok : Erdos688CoveringDag.Specs.GreedySieveComplementProductCoveringAdapterSpec := by
  intro n P _ hp hprod
  obtain ⟨a, ha⟩ := finite_covering_estimate P hp (Finset.Icc 1 n)
  refine ⟨a, fun m hm => ?_⟩
  by_contra! h
  have hr : m ∈ survivors (Finset.Icc 1 n) P a := Finset.mem_filter.mpr ⟨hm, h⟩
  have hpCard : 1 ≤ (survivors (Finset.Icc 1 n) P a).card :=
    Finset.card_pos.mpr ⟨m, hr⟩
  have hpReal : (1 : ℝ) ≤ (survivors (Finset.Icc 1 n) P a).card := by exact_mod_cast hpCard
  have hc : (Finset.Icc 1 n).card = n := by simp
  rw [hc] at ha
  exact (not_lt_of_ge hpReal) (ha.trans_lt hprod)

end Erdos688CoveringDag.GreedySieveComplementProductCoveringAdapter
