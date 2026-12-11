/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under te/b40-ternary-goldbach-min-reps-odd-9-to-99/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Minimum Unordered Prime-Triple Count r₃(N) ≥ C for All Odd Integers 9 ≤ N ≤ 99 (`min_{9 <= N <= 99, N odd} |{(p1, p2, p3) prime : p1 <= p2 <= p3, p1 + p2 + p3 = N}| >= C  (1 -> sharp 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N ∈ (Finset.Icc 9 99).filter (fun n => n % 2 = 1), C ≤ ((((Finset.Icc 2 N ×ˢ (Finset.Icc 2 N ×ˢ Finset.Icc 2 N)).filter (fun t => Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = N)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4096

private def eligible (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 2 N ×ˢ (Finset.Icc 2 N ×ˢ Finset.Icc 2 N)).filter
      (fun t => Nat.Prime t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = N)

private theorem ofWitness (N : ℕ) (s : Finset (ℕ × ℕ × ℕ))
    (hs : s.card = 2) (he : s ⊆ eligible N) :
    (2 : ℝ) ≤ (eligible N).card := by
  have h := Finset.card_le_card he
  rw [hs] at h
  exact_mod_cast h
private theorem countAt4 : (2 : ℝ) ≤ (eligible 9).card := by
  refine ofWitness 9 {(2, 2, 5), (3, 3, 3)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt5 : (2 : ℝ) ≤ (eligible 11).card := by
  refine ofWitness 11 {(2, 2, 7), (3, 3, 5)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt6 : (2 : ℝ) ≤ (eligible 13).card := by
  refine ofWitness 13 {(3, 3, 7), (3, 5, 5)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt7 : (2 : ℝ) ≤ (eligible 15).card := by
  refine ofWitness 15 {(2, 2, 11), (3, 5, 7)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt8 : (2 : ℝ) ≤ (eligible 17).card := by
  refine ofWitness 17 {(2, 2, 13), (3, 3, 11)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt9 : (2 : ℝ) ≤ (eligible 19).card := by
  refine ofWitness 19 {(3, 3, 13), (3, 5, 11)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt10 : (2 : ℝ) ≤ (eligible 21).card := by
  refine ofWitness 21 {(2, 2, 17), (3, 5, 13)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt11 : (2 : ℝ) ≤ (eligible 23).card := by
  refine ofWitness 23 {(2, 2, 19), (3, 3, 17)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt12 : (2 : ℝ) ≤ (eligible 25).card := by
  refine ofWitness 25 {(3, 3, 19), (3, 5, 17)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt13 : (2 : ℝ) ≤ (eligible 27).card := by
  refine ofWitness 27 {(2, 2, 23), (3, 5, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt14 : (2 : ℝ) ≤ (eligible 29).card := by
  refine ofWitness 29 {(3, 3, 23), (3, 7, 19)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt15 : (2 : ℝ) ≤ (eligible 31).card := by
  refine ofWitness 31 {(3, 5, 23), (3, 11, 17)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt16 : (2 : ℝ) ≤ (eligible 33).card := by
  refine ofWitness 33 {(2, 2, 29), (3, 7, 23)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt17 : (2 : ℝ) ≤ (eligible 35).card := by
  refine ofWitness 35 {(2, 2, 31), (3, 3, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt18 : (2 : ℝ) ≤ (eligible 37).card := by
  refine ofWitness 37 {(3, 3, 31), (3, 5, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt19 : (2 : ℝ) ≤ (eligible 39).card := by
  refine ofWitness 39 {(3, 5, 31), (3, 7, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt20 : (2 : ℝ) ≤ (eligible 41).card := by
  refine ofWitness 41 {(2, 2, 37), (3, 7, 31)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt21 : (2 : ℝ) ≤ (eligible 43).card := by
  refine ofWitness 43 {(3, 3, 37), (3, 11, 29)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt22 : (2 : ℝ) ≤ (eligible 45).card := by
  refine ofWitness 45 {(2, 2, 41), (3, 5, 37)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt23 : (2 : ℝ) ≤ (eligible 47).card := by
  refine ofWitness 47 {(2, 2, 43), (3, 3, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt24 : (2 : ℝ) ≤ (eligible 49).card := by
  refine ofWitness 49 {(3, 3, 43), (3, 5, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt25 : (2 : ℝ) ≤ (eligible 51).card := by
  refine ofWitness 51 {(2, 2, 47), (3, 5, 43)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt26 : (2 : ℝ) ≤ (eligible 53).card := by
  refine ofWitness 53 {(3, 3, 47), (3, 7, 43)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt27 : (2 : ℝ) ≤ (eligible 55).card := by
  refine ofWitness 55 {(3, 5, 47), (3, 11, 41)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt28 : (2 : ℝ) ≤ (eligible 57).card := by
  refine ofWitness 57 {(2, 2, 53), (3, 7, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt29 : (2 : ℝ) ≤ (eligible 59).card := by
  refine ofWitness 59 {(3, 3, 53), (3, 13, 43)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt30 : (2 : ℝ) ≤ (eligible 61).card := by
  refine ofWitness 61 {(3, 5, 53), (3, 11, 47)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt31 : (2 : ℝ) ≤ (eligible 63).card := by
  refine ofWitness 63 {(2, 2, 59), (3, 7, 53)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt32 : (2 : ℝ) ≤ (eligible 65).card := by
  refine ofWitness 65 {(2, 2, 61), (3, 3, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt33 : (2 : ℝ) ≤ (eligible 67).card := by
  refine ofWitness 67 {(3, 3, 61), (3, 5, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt34 : (2 : ℝ) ≤ (eligible 69).card := by
  refine ofWitness 69 {(3, 5, 61), (3, 7, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt35 : (2 : ℝ) ≤ (eligible 71).card := by
  refine ofWitness 71 {(2, 2, 67), (3, 7, 61)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt36 : (2 : ℝ) ≤ (eligible 73).card := by
  refine ofWitness 73 {(3, 3, 67), (3, 11, 59)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt37 : (2 : ℝ) ≤ (eligible 75).card := by
  refine ofWitness 75 {(2, 2, 71), (3, 5, 67)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt38 : (2 : ℝ) ≤ (eligible 77).card := by
  refine ofWitness 77 {(2, 2, 73), (3, 3, 71)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt39 : (2 : ℝ) ≤ (eligible 79).card := by
  refine ofWitness 79 {(3, 3, 73), (3, 5, 71)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt40 : (2 : ℝ) ≤ (eligible 81).card := by
  refine ofWitness 81 {(3, 5, 73), (3, 7, 71)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt41 : (2 : ℝ) ≤ (eligible 83).card := by
  refine ofWitness 83 {(2, 2, 79), (3, 7, 73)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt42 : (2 : ℝ) ≤ (eligible 85).card := by
  refine ofWitness 85 {(3, 3, 79), (3, 11, 71)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt43 : (2 : ℝ) ≤ (eligible 87).card := by
  refine ofWitness 87 {(2, 2, 83), (3, 5, 79)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt44 : (2 : ℝ) ≤ (eligible 89).card := by
  refine ofWitness 89 {(3, 3, 83), (3, 7, 79)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt45 : (2 : ℝ) ≤ (eligible 91).card := by
  refine ofWitness 91 {(3, 5, 83), (3, 17, 71)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt46 : (2 : ℝ) ≤ (eligible 93).card := by
  refine ofWitness 93 {(2, 2, 89), (3, 7, 83)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt47 : (2 : ℝ) ≤ (eligible 95).card := by
  refine ofWitness 95 {(3, 3, 89), (3, 13, 79)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt48 : (2 : ℝ) ≤ (eligible 97).card := by
  refine ofWitness 97 {(3, 5, 89), (3, 11, 83)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem countAt49 : (2 : ℝ) ≤ (eligible 99).card := by
  refine ofWitness 99 {(3, 7, 89), (3, 13, 83)} (by decide) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    norm_num [eligible, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

private theorem block0 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 19) :
    (2 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt4
  · exact countAt5
  · exact countAt6
  · exact countAt7
  · exact countAt8
  · exact countAt9
  · exact countAt10
  · exact countAt11
  · exact countAt12
  · exact countAt13
  · exact countAt14
  · exact countAt15
  · exact countAt16
  · exact countAt17
  · exact countAt18
  · exact countAt19

private theorem block1 (m : ℕ) (hlo : 20 ≤ m) (hhi : m ≤ 35) :
    (2 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt20
  · exact countAt21
  · exact countAt22
  · exact countAt23
  · exact countAt24
  · exact countAt25
  · exact countAt26
  · exact countAt27
  · exact countAt28
  · exact countAt29
  · exact countAt30
  · exact countAt31
  · exact countAt32
  · exact countAt33
  · exact countAt34
  · exact countAt35

private theorem block2 (m : ℕ) (hlo : 36 ≤ m) (hhi : m ≤ 49) :
    (2 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  interval_cases m
  · exact countAt36
  · exact countAt37
  · exact countAt38
  · exact countAt39
  · exact countAt40
  · exact countAt41
  · exact countAt42
  · exact countAt43
  · exact countAt44
  · exact countAt45
  · exact countAt46
  · exact countAt47
  · exact countAt48
  · exact countAt49

private theorem oddCount (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 49) :
    (2 : ℝ) ≤ (eligible (2 * m + 1)).card := by
  by_cases h0 : m ≤ 19
  · exact block0 m (by omega) h0
  by_cases h1 : m ≤ 35
  · exact block1 m (by omega) h1
  exact block2 m (by omega) hhi

theorem target_bound : target_pred 2 := by
  intro N hN
  have ⟨hR, hOdd⟩ := Finset.mem_filter.mp hN
  have ⟨hL, hU⟩ := Finset.mem_Icc.mp hR
  let m := N / 2
  have hNm : N = 2 * m + 1 := by dsimp [m]; omega
  change (2 : ℝ) ≤ (eligible N).card
  rw [hNm]
  apply oddCount <;> omega

end SharpBounds

#print axioms SharpBounds.target_bound
