/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under te/b37-ternary-goldbach-min-triples-odd-25-to-301/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Ternary Goldbach Multiplicity Floor: Every Odd N ∈ [25, 301] Has ≥ C Unordered Prime Triples (`min_{12 <= m <= 150} |{(p, q) : p <= q <= 2m+1-p-q all prime}| >= C  (sharp minimum = 5 at N = 25)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, 12 ≤ m ∧ m ≤ 150 → C ≤ ((((Finset.Icc 2 (2 * m + 1) ×ˢ Finset.Icc 2 (2 * m + 1)).filter (fun pq => pq.1 ≤ pq.2 ∧ pq.1 + 2 * pq.2 ≤ 2 * m + 1 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ Nat.Prime (2 * m + 1 - pq.1 - pq.2))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4096

private def eligible (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
      (fun pq => pq.1 ≤ pq.2 ∧ pq.1 + 2 * pq.2 ≤ N ∧ Nat.Prime pq.1 ∧
        Nat.Prime pq.2 ∧ Nat.Prime (N - pq.1 - pq.2))

private theorem ofWitness (N : ℕ) (s : Finset (ℕ × ℕ))
    (hs : s.card = 5) (he : s ⊆ eligible N) :
    (5 : ℝ) ≤ (eligible N).card := by
  have h := Finset.card_le_card he
  rw [hs] at h
  exact_mod_cast h
private theorem countAt12 : (5 : ℝ) ≤ (eligible 25).card := by
  refine ofWitness 25 {(3, 3), (3, 5), (3, 11), (5, 7), (7, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt13 : (5 : ℝ) ≤ (eligible 27).card := by
  refine ofWitness 27 {(2, 2), (3, 5), (3, 7), (3, 11), (5, 5)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt14 : (5 : ℝ) ≤ (eligible 29).card := by
  refine ofWitness 29 {(3, 3), (3, 7), (3, 13), (5, 5), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt15 : (5 : ℝ) ≤ (eligible 31).card := by
  refine ofWitness 31 {(3, 5), (3, 11), (5, 7), (5, 13), (7, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt16 : (5 : ℝ) ≤ (eligible 33).card := by
  refine ofWitness 33 {(2, 2), (3, 7), (3, 11), (3, 13), (5, 5)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt17 : (5 : ℝ) ≤ (eligible 35).card := by
  refine ofWitness 35 {(2, 2), (3, 3), (3, 13), (5, 7), (5, 11)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt18 : (5 : ℝ) ≤ (eligible 37).card := by
  refine ofWitness 37 {(3, 3), (3, 5), (3, 11), (3, 17), (5, 13)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt19 : (5 : ℝ) ≤ (eligible 39).card := by
  refine ofWitness 39 {(3, 5), (3, 7), (3, 13), (3, 17), (5, 5)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt20 : (5 : ℝ) ≤ (eligible 41).card := by
  refine ofWitness 41 {(2, 2), (3, 7), (3, 19), (5, 5), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt21 : (5 : ℝ) ≤ (eligible 43).card := by
  refine ofWitness 43 {(3, 3), (3, 11), (3, 17), (5, 7), (5, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt22 : (5 : ℝ) ≤ (eligible 45).card := by
  refine ofWitness 45 {(2, 2), (3, 5), (3, 11), (3, 13), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt23 : (5 : ℝ) ≤ (eligible 47).card := by
  refine ofWitness 47 {(2, 2), (3, 3), (3, 7), (3, 13), (5, 5)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt24 : (5 : ℝ) ≤ (eligible 49).card := by
  refine ofWitness 49 {(3, 3), (3, 5), (3, 17), (3, 23), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt25 : (5 : ℝ) ≤ (eligible 51).card := by
  refine ofWitness 51 {(2, 2), (3, 5), (3, 7), (3, 11), (3, 17)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt26 : (5 : ℝ) ≤ (eligible 53).card := by
  refine ofWitness 53 {(3, 3), (3, 7), (3, 13), (3, 19), (5, 5)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt27 : (5 : ℝ) ≤ (eligible 55).card := by
  refine ofWitness 55 {(3, 5), (3, 11), (3, 23), (5, 7), (5, 13)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt28 : (5 : ℝ) ≤ (eligible 57).card := by
  refine ofWitness 57 {(2, 2), (3, 7), (3, 11), (3, 13), (3, 17)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt29 : (5 : ℝ) ≤ (eligible 59).card := by
  refine ofWitness 59 {(3, 3), (3, 13), (3, 19), (5, 7), (5, 11)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt30 : (5 : ℝ) ≤ (eligible 61).card := by
  refine ofWitness 61 {(3, 5), (3, 11), (3, 17), (3, 29), (5, 13)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt31 : (5 : ℝ) ≤ (eligible 63).card := by
  refine ofWitness 63 {(2, 2), (3, 7), (3, 13), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt32 : (5 : ℝ) ≤ (eligible 65).card := by
  refine ofWitness 65 {(2, 2), (3, 3), (3, 19), (3, 31), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt33 : (5 : ℝ) ≤ (eligible 67).card := by
  refine ofWitness 67 {(3, 3), (3, 5), (3, 11), (3, 17), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt34 : (5 : ℝ) ≤ (eligible 69).card := by
  refine ofWitness 69 {(3, 5), (3, 7), (3, 13), (3, 19), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt35 : (5 : ℝ) ≤ (eligible 71).card := by
  refine ofWitness 71 {(2, 2), (3, 7), (3, 31), (5, 5), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt36 : (5 : ℝ) ≤ (eligible 73).card := by
  refine ofWitness 73 {(3, 3), (3, 11), (3, 17), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt37 : (5 : ℝ) ≤ (eligible 75).card := by
  refine ofWitness 75 {(2, 2), (3, 5), (3, 11), (3, 13), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt38 : (5 : ℝ) ≤ (eligible 77).card := by
  refine ofWitness 77 {(2, 2), (3, 3), (3, 7), (3, 13), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt39 : (5 : ℝ) ≤ (eligible 79).card := by
  refine ofWitness 79 {(3, 3), (3, 5), (3, 17), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt40 : (5 : ℝ) ≤ (eligible 81).card := by
  refine ofWitness 81 {(3, 5), (3, 7), (3, 11), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt41 : (5 : ℝ) ≤ (eligible 83).card := by
  refine ofWitness 83 {(2, 2), (3, 7), (3, 13), (3, 19), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt42 : (5 : ℝ) ≤ (eligible 85).card := by
  refine ofWitness 85 {(3, 3), (3, 11), (3, 23), (3, 29), (3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt43 : (5 : ℝ) ≤ (eligible 87).card := by
  refine ofWitness 87 {(2, 2), (3, 5), (3, 11), (3, 13), (3, 17)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt44 : (5 : ℝ) ≤ (eligible 89).card := by
  refine ofWitness 89 {(3, 3), (3, 7), (3, 13), (3, 19), (3, 43)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt45 : (5 : ℝ) ≤ (eligible 91).card := by
  refine ofWitness 91 {(3, 5), (3, 17), (3, 29), (3, 41), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt46 : (5 : ℝ) ≤ (eligible 93).card := by
  refine ofWitness 93 {(2, 2), (3, 7), (3, 11), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt47 : (5 : ℝ) ≤ (eligible 95).card := by
  refine ofWitness 95 {(3, 3), (3, 13), (3, 19), (3, 31), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt48 : (5 : ℝ) ≤ (eligible 97).card := by
  refine ofWitness 97 {(3, 5), (3, 11), (3, 23), (3, 41), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt49 : (5 : ℝ) ≤ (eligible 99).card := by
  refine ofWitness 99 {(3, 7), (3, 13), (3, 17), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt50 : (5 : ℝ) ≤ (eligible 101).card := by
  refine ofWitness 101 {(2, 2), (3, 19), (3, 31), (3, 37), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt51 : (5 : ℝ) ≤ (eligible 103).card := by
  refine ofWitness 103 {(3, 3), (3, 11), (3, 17), (3, 29), (3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt52 : (5 : ℝ) ≤ (eligible 105).card := by
  refine ofWitness 105 {(2, 2), (3, 5), (3, 13), (3, 19), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt53 : (5 : ℝ) ≤ (eligible 107).card := by
  refine ofWitness 107 {(2, 2), (3, 3), (3, 7), (3, 31), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt54 : (5 : ℝ) ≤ (eligible 109).card := by
  refine ofWitness 109 {(3, 3), (3, 5), (3, 17), (3, 23), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt55 : (5 : ℝ) ≤ (eligible 111).card := by
  refine ofWitness 111 {(2, 2), (3, 5), (3, 7), (3, 11), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt56 : (5 : ℝ) ≤ (eligible 113).card := by
  refine ofWitness 113 {(2, 2), (3, 3), (3, 7), (3, 13), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt57 : (5 : ℝ) ≤ (eligible 115).card := by
  refine ofWitness 115 {(3, 3), (3, 5), (3, 11), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt58 : (5 : ℝ) ≤ (eligible 117).card := by
  refine ofWitness 117 {(2, 2), (3, 5), (3, 7), (3, 11), (3, 13)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt59 : (5 : ℝ) ≤ (eligible 119).card := by
  refine ofWitness 119 {(3, 3), (3, 7), (3, 13), (3, 19), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt60 : (5 : ℝ) ≤ (eligible 121).card := by
  refine ofWitness 121 {(3, 5), (3, 11), (3, 17), (3, 29), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt61 : (5 : ℝ) ≤ (eligible 123).card := by
  refine ofWitness 123 {(3, 7), (3, 11), (3, 13), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt62 : (5 : ℝ) ≤ (eligible 125).card := by
  refine ofWitness 125 {(3, 13), (3, 19), (3, 43), (3, 61), (5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt63 : (5 : ℝ) ≤ (eligible 127).card := by
  refine ofWitness 127 {(3, 11), (3, 17), (3, 23), (3, 41), (3, 53)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt64 : (5 : ℝ) ≤ (eligible 129).card := by
  refine ofWitness 129 {(3, 13), (3, 17), (3, 19), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt65 : (5 : ℝ) ≤ (eligible 131).card := by
  refine ofWitness 131 {(2, 2), (3, 19), (3, 31), (3, 61), (5, 13)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt66 : (5 : ℝ) ≤ (eligible 133).card := by
  refine ofWitness 133 {(3, 3), (3, 17), (3, 23), (3, 29), (3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt67 : (5 : ℝ) ≤ (eligible 135).card := by
  refine ofWitness 135 {(2, 2), (3, 5), (3, 19), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt68 : (5 : ℝ) ≤ (eligible 137).card := by
  refine ofWitness 137 {(3, 3), (3, 7), (3, 31), (3, 37), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt69 : (5 : ℝ) ≤ (eligible 139).card := by
  refine ofWitness 139 {(3, 5), (3, 23), (3, 29), (3, 47), (3, 53)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt70 : (5 : ℝ) ≤ (eligible 141).card := by
  refine ofWitness 141 {(2, 2), (3, 7), (3, 11), (3, 29), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt71 : (5 : ℝ) ≤ (eligible 143).card := by
  refine ofWitness 143 {(2, 2), (3, 3), (3, 13), (3, 31), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt72 : (5 : ℝ) ≤ (eligible 145).card := by
  refine ofWitness 145 {(3, 3), (3, 5), (3, 11), (3, 29), (3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt73 : (5 : ℝ) ≤ (eligible 147).card := by
  refine ofWitness 147 {(3, 5), (3, 7), (3, 13), (3, 17), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt74 : (5 : ℝ) ≤ (eligible 149).card := by
  refine ofWitness 149 {(3, 7), (3, 19), (3, 37), (3, 43), (3, 67)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt75 : (5 : ℝ) ≤ (eligible 151).card := by
  refine ofWitness 151 {(3, 11), (3, 17), (3, 41), (3, 47), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt76 : (5 : ℝ) ≤ (eligible 153).card := by
  refine ofWitness 153 {(2, 2), (3, 11), (3, 13), (3, 19), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt77 : (5 : ℝ) ≤ (eligible 155).card := by
  refine ofWitness 155 {(2, 2), (3, 3), (3, 13), (3, 43), (3, 73)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt78 : (5 : ℝ) ≤ (eligible 157).card := by
  refine ofWitness 157 {(3, 3), (3, 5), (3, 17), (3, 23), (3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt79 : (5 : ℝ) ≤ (eligible 159).card := by
  refine ofWitness 159 {(3, 5), (3, 7), (3, 17), (3, 19), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt80 : (5 : ℝ) ≤ (eligible 161).card := by
  refine ofWitness 161 {(2, 2), (3, 7), (3, 19), (3, 31), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt81 : (5 : ℝ) ≤ (eligible 163).card := by
  refine ofWitness 163 {(3, 3), (3, 11), (3, 23), (3, 29), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt82 : (5 : ℝ) ≤ (eligible 165).card := by
  refine ofWitness 165 {(3, 5), (3, 11), (3, 13), (3, 23), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt83 : (5 : ℝ) ≤ (eligible 167).card := by
  refine ofWitness 167 {(2, 2), (3, 7), (3, 13), (3, 37), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt84 : (5 : ℝ) ≤ (eligible 169).card := by
  refine ofWitness 169 {(3, 3), (3, 17), (3, 29), (3, 53), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt85 : (5 : ℝ) ≤ (eligible 171).card := by
  refine ofWitness 171 {(2, 2), (3, 5), (3, 11), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt86 : (5 : ℝ) ≤ (eligible 173).card := by
  refine ofWitness 173 {(3, 3), (3, 7), (3, 13), (3, 19), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt87 : (5 : ℝ) ≤ (eligible 175).card := by
  refine ofWitness 175 {(3, 5), (3, 23), (3, 41), (3, 59), (3, 71)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt88 : (5 : ℝ) ≤ (eligible 177).card := by
  refine ofWitness 177 {(2, 2), (3, 7), (3, 11), (3, 17), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt89 : (5 : ℝ) ≤ (eligible 179).card := by
  refine ofWitness 179 {(3, 3), (3, 13), (3, 19), (3, 37), (3, 67)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt90 : (5 : ℝ) ≤ (eligible 181).card := by
  refine ofWitness 181 {(3, 5), (3, 11), (3, 29), (3, 41), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt91 : (5 : ℝ) ≤ (eligible 183).card := by
  refine ofWitness 183 {(2, 2), (3, 7), (3, 13), (3, 17), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt92 : (5 : ℝ) ≤ (eligible 185).card := by
  refine ofWitness 185 {(2, 2), (3, 3), (3, 19), (3, 31), (3, 43)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt93 : (5 : ℝ) ≤ (eligible 187).card := by
  refine ofWitness 187 {(3, 3), (3, 5), (3, 11), (3, 17), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt94 : (5 : ℝ) ≤ (eligible 189).card := by
  refine ofWitness 189 {(3, 5), (3, 7), (3, 13), (3, 19), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt95 : (5 : ℝ) ≤ (eligible 191).card := by
  refine ofWitness 191 {(3, 7), (3, 31), (3, 37), (3, 61), (3, 79)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt96 : (5 : ℝ) ≤ (eligible 193).card := by
  refine ofWitness 193 {(3, 11), (3, 17), (3, 23), (3, 41), (3, 53)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt97 : (5 : ℝ) ≤ (eligible 195).card := by
  refine ofWitness 195 {(2, 2), (3, 11), (3, 13), (3, 19), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt98 : (5 : ℝ) ≤ (eligible 197).card := by
  refine ofWitness 197 {(2, 2), (3, 3), (3, 13), (3, 31), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt99 : (5 : ℝ) ≤ (eligible 199).card := by
  refine ofWitness 199 {(3, 3), (3, 5), (3, 17), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt100 : (5 : ℝ) ≤ (eligible 201).card := by
  refine ofWitness 201 {(2, 2), (3, 5), (3, 7), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt101 : (5 : ℝ) ≤ (eligible 203).card := by
  refine ofWitness 203 {(2, 2), (3, 3), (3, 7), (3, 19), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt102 : (5 : ℝ) ≤ (eligible 205).card := by
  refine ofWitness 205 {(3, 3), (3, 5), (3, 11), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt103 : (5 : ℝ) ≤ (eligible 207).card := by
  refine ofWitness 207 {(3, 5), (3, 7), (3, 11), (3, 13), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt104 : (5 : ℝ) ≤ (eligible 209).card := by
  refine ofWitness 209 {(3, 7), (3, 13), (3, 43), (3, 67), (3, 79)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt105 : (5 : ℝ) ≤ (eligible 211).card := by
  refine ofWitness 211 {(3, 11), (3, 17), (3, 29), (3, 41), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt106 : (5 : ℝ) ≤ (eligible 213).card := by
  refine ofWitness 213 {(3, 11), (3, 13), (3, 17), (3, 19), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt107 : (5 : ℝ) ≤ (eligible 215).card := by
  refine ofWitness 215 {(2, 2), (3, 13), (3, 19), (3, 31), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt108 : (5 : ℝ) ≤ (eligible 217).card := by
  refine ofWitness 217 {(3, 3), (3, 17), (3, 23), (3, 41), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt109 : (5 : ℝ) ≤ (eligible 219).card := by
  refine ofWitness 219 {(3, 5), (3, 17), (3, 19), (3, 23), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt110 : (5 : ℝ) ≤ (eligible 221).card := by
  refine ofWitness 221 {(3, 7), (3, 19), (3, 37), (3, 61), (3, 67)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt111 : (5 : ℝ) ≤ (eligible 223).card := by
  refine ofWitness 223 {(3, 23), (3, 29), (3, 41), (3, 47), (3, 53)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt112 : (5 : ℝ) ≤ (eligible 225).card := by
  refine ofWitness 225 {(3, 11), (3, 23), (3, 29), (3, 31), (3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt113 : (5 : ℝ) ≤ (eligible 227).card := by
  refine ofWitness 227 {(2, 2), (3, 13), (3, 31), (3, 43), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt114 : (5 : ℝ) ≤ (eligible 229).card := by
  refine ofWitness 229 {(3, 3), (3, 29), (3, 47), (3, 53), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt115 : (5 : ℝ) ≤ (eligible 231).card := by
  refine ofWitness 231 {(2, 2), (3, 5), (3, 17), (3, 29), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt116 : (5 : ℝ) ≤ (eligible 233).card := by
  refine ofWitness 233 {(2, 2), (3, 3), (3, 7), (3, 19), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt117 : (5 : ℝ) ≤ (eligible 235).card := by
  refine ofWitness 235 {(3, 3), (3, 5), (3, 41), (3, 53), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt118 : (5 : ℝ) ≤ (eligible 237).card := by
  refine ofWitness 237 {(2, 2), (3, 5), (3, 7), (3, 11), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt119 : (5 : ℝ) ≤ (eligible 239).card := by
  refine ofWitness 239 {(3, 3), (3, 7), (3, 13), (3, 37), (3, 43)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt120 : (5 : ℝ) ≤ (eligible 241).card := by
  refine ofWitness 241 {(3, 5), (3, 11), (3, 41), (3, 47), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt121 : (5 : ℝ) ≤ (eligible 243).card := by
  refine ofWitness 243 {(2, 2), (3, 7), (3, 11), (3, 13), (3, 17)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt122 : (5 : ℝ) ≤ (eligible 245).card := by
  refine ofWitness 245 {(2, 2), (3, 3), (3, 13), (3, 19), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt123 : (5 : ℝ) ≤ (eligible 247).card := by
  refine ofWitness 247 {(3, 3), (3, 5), (3, 11), (3, 17), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt124 : (5 : ℝ) ≤ (eligible 249).card := by
  refine ofWitness 249 {(3, 5), (3, 7), (3, 13), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt125 : (5 : ℝ) ≤ (eligible 251).card := by
  refine ofWitness 251 {(3, 7), (3, 19), (3, 37), (3, 67), (3, 97)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt126 : (5 : ℝ) ≤ (eligible 253).card := by
  refine ofWitness 253 {(3, 11), (3, 17), (3, 23), (3, 53), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt127 : (5 : ℝ) ≤ (eligible 255).card := by
  refine ofWitness 255 {(2, 2), (3, 11), (3, 13), (3, 19), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt128 : (5 : ℝ) ≤ (eligible 257).card := by
  refine ofWitness 257 {(3, 3), (3, 13), (3, 31), (3, 43), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt129 : (5 : ℝ) ≤ (eligible 259).card := by
  refine ofWitness 259 {(3, 5), (3, 17), (3, 23), (3, 29), (3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt130 : (5 : ℝ) ≤ (eligible 261).card := by
  refine ofWitness 261 {(2, 2), (3, 7), (3, 17), (3, 19), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt131 : (5 : ℝ) ≤ (eligible 263).card := by
  refine ofWitness 263 {(3, 3), (3, 19), (3, 31), (3, 37), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt132 : (5 : ℝ) ≤ (eligible 265).card := by
  refine ofWitness 265 {(3, 5), (3, 11), (3, 23), (3, 29), (3, 71)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt133 : (5 : ℝ) ≤ (eligible 267).card := by
  refine ofWitness 267 {(2, 2), (3, 7), (3, 13), (3, 23), (3, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt134 : (5 : ℝ) ≤ (eligible 269).card := by
  refine ofWitness 269 {(3, 3), (3, 37), (3, 43), (3, 67), (3, 73)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt135 : (5 : ℝ) ≤ (eligible 271).card := by
  refine ofWitness 271 {(3, 5), (3, 11), (3, 17), (3, 29), (3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt136 : (5 : ℝ) ≤ (eligible 273).card := by
  refine ofWitness 273 {(2, 2), (3, 7), (3, 13), (3, 19), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt137 : (5 : ℝ) ≤ (eligible 275).card := by
  refine ofWitness 275 {(2, 2), (3, 3), (3, 31), (3, 43), (3, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt138 : (5 : ℝ) ≤ (eligible 277).card := by
  refine ofWitness 277 {(3, 3), (3, 5), (3, 11), (3, 17), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt139 : (5 : ℝ) ≤ (eligible 279).card := by
  refine ofWitness 279 {(3, 5), (3, 7), (3, 13), (3, 19), (3, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt140 : (5 : ℝ) ≤ (eligible 281).card := by
  refine ofWitness 281 {(2, 2), (3, 7), (3, 37), (3, 67), (3, 79)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt141 : (5 : ℝ) ≤ (eligible 283).card := by
  refine ofWitness 283 {(3, 3), (3, 11), (3, 17), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt142 : (5 : ℝ) ≤ (eligible 285).card := by
  refine ofWitness 285 {(2, 2), (3, 5), (3, 11), (3, 13), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt143 : (5 : ℝ) ≤ (eligible 287).card := by
  refine ofWitness 287 {(2, 2), (3, 3), (3, 7), (3, 13), (3, 43)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt144 : (5 : ℝ) ≤ (eligible 289).card := by
  refine ofWitness 289 {(3, 3), (3, 5), (3, 17), (3, 23), (3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt145 : (5 : ℝ) ≤ (eligible 291).card := by
  refine ofWitness 291 {(3, 5), (3, 7), (3, 11), (3, 17), (3, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt146 : (5 : ℝ) ≤ (eligible 293).card := by
  refine ofWitness 293 {(3, 7), (3, 13), (3, 19), (3, 61), (3, 67)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt147 : (5 : ℝ) ≤ (eligible 295).card := by
  refine ofWitness 295 {(3, 11), (3, 23), (3, 29), (3, 41), (3, 53)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt148 : (5 : ℝ) ≤ (eligible 297).card := by
  refine ofWitness 297 {(2, 2), (3, 11), (3, 13), (3, 17), (3, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt149 : (5 : ℝ) ≤ (eligible 299).card := by
  refine ofWitness 299 {(3, 3), (3, 13), (3, 19), (3, 67), (3, 73)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt150 : (5 : ℝ) ≤ (eligible 301).card := by
  refine ofWitness 301 {(3, 5), (3, 17), (3, 29), (3, 41), (3, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem block0 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 27) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt12
  · exact countAt13
  · exact countAt14
  · exact countAt15
  · exact countAt16
  · exact countAt17
  · exact countAt18
  · exact countAt19
  · exact countAt20
  · exact countAt21
  · exact countAt22
  · exact countAt23
  · exact countAt24
  · exact countAt25
  · exact countAt26
  · exact countAt27

private theorem block1 (m : ℕ) (hlo : 28 ≤ m) (hhi : m ≤ 43) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt28
  · exact countAt29
  · exact countAt30
  · exact countAt31
  · exact countAt32
  · exact countAt33
  · exact countAt34
  · exact countAt35
  · exact countAt36
  · exact countAt37
  · exact countAt38
  · exact countAt39
  · exact countAt40
  · exact countAt41
  · exact countAt42
  · exact countAt43

private theorem block2 (m : ℕ) (hlo : 44 ≤ m) (hhi : m ≤ 59) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt44
  · exact countAt45
  · exact countAt46
  · exact countAt47
  · exact countAt48
  · exact countAt49
  · exact countAt50
  · exact countAt51
  · exact countAt52
  · exact countAt53
  · exact countAt54
  · exact countAt55
  · exact countAt56
  · exact countAt57
  · exact countAt58
  · exact countAt59

private theorem block3 (m : ℕ) (hlo : 60 ≤ m) (hhi : m ≤ 75) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt60
  · exact countAt61
  · exact countAt62
  · exact countAt63
  · exact countAt64
  · exact countAt65
  · exact countAt66
  · exact countAt67
  · exact countAt68
  · exact countAt69
  · exact countAt70
  · exact countAt71
  · exact countAt72
  · exact countAt73
  · exact countAt74
  · exact countAt75

private theorem block4 (m : ℕ) (hlo : 76 ≤ m) (hhi : m ≤ 91) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt76
  · exact countAt77
  · exact countAt78
  · exact countAt79
  · exact countAt80
  · exact countAt81
  · exact countAt82
  · exact countAt83
  · exact countAt84
  · exact countAt85
  · exact countAt86
  · exact countAt87
  · exact countAt88
  · exact countAt89
  · exact countAt90
  · exact countAt91

private theorem block5 (m : ℕ) (hlo : 92 ≤ m) (hhi : m ≤ 107) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt92
  · exact countAt93
  · exact countAt94
  · exact countAt95
  · exact countAt96
  · exact countAt97
  · exact countAt98
  · exact countAt99
  · exact countAt100
  · exact countAt101
  · exact countAt102
  · exact countAt103
  · exact countAt104
  · exact countAt105
  · exact countAt106
  · exact countAt107

private theorem block6 (m : ℕ) (hlo : 108 ≤ m) (hhi : m ≤ 123) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt108
  · exact countAt109
  · exact countAt110
  · exact countAt111
  · exact countAt112
  · exact countAt113
  · exact countAt114
  · exact countAt115
  · exact countAt116
  · exact countAt117
  · exact countAt118
  · exact countAt119
  · exact countAt120
  · exact countAt121
  · exact countAt122
  · exact countAt123

private theorem block7 (m : ℕ) (hlo : 124 ≤ m) (hhi : m ≤ 139) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt124
  · exact countAt125
  · exact countAt126
  · exact countAt127
  · exact countAt128
  · exact countAt129
  · exact countAt130
  · exact countAt131
  · exact countAt132
  · exact countAt133
  · exact countAt134
  · exact countAt135
  · exact countAt136
  · exact countAt137
  · exact countAt138
  · exact countAt139

private theorem block8 (m : ℕ) (hlo : 140 ≤ m) (hhi : m ≤ 150) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt140
  · exact countAt141
  · exact countAt142
  · exact countAt143
  · exact countAt144
  · exact countAt145
  · exact countAt146
  · exact countAt147
  · exact countAt148
  · exact countAt149
  · exact countAt150

private theorem oddCount (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 150) :
    (5 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  by_cases h0 : m ≤ 27
  · exact block0 m (by omega) h0
  by_cases h1 : m ≤ 43
  · exact block1 m (by omega) h1
  by_cases h2 : m ≤ 59
  · exact block2 m (by omega) h2
  by_cases h3 : m ≤ 75
  · exact block3 m (by omega) h3
  by_cases h4 : m ≤ 91
  · exact block4 m (by omega) h4
  by_cases h5 : m ≤ 107
  · exact block5 m (by omega) h5
  by_cases h6 : m ≤ 123
  · exact block6 m (by omega) h6
  by_cases h7 : m ≤ 139
  · exact block7 m (by omega) h7
  exact block8 m (by omega) hhi

theorem target_bound : target_pred 5 := by
  intro m ⟨hl, hu⟩
  exact oddCount m hl hu

end SharpBounds

#print axioms SharpBounds.target_bound
