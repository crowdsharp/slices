/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  private theorem witnessMem {p : ℕ → Prop} {inst : DecidablePred p} {t : ℕ}
    (h : t ∈ Finset.Icc 3 200 ∧ p t) : t ∈ @Finset.filter ℕ p inst (Finset.Icc 3 200) :=
  (@Finset.mem_filter ℕ p inst _ _).mpr h

theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/b44-sierpinski-five-over-p-odd-primes-le-200/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Sierpiński 5/p Conjecture Verification Count #{3 ≤ p ≤ 200 Prime : 5/p = 1/x + 1/y + 1/z} ≥ C (All 45) (`|{3 <= p <= 200 prime : exists 1 <= x <= y <= z <= 8000, 5*x*y*z = p*(x*y + x*z + y*z)}| >= C  (40 -> sharp 45)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ ∃ x ∈ Finset.Icc 1 8000, ∃ y ∈ Finset.Icc x 8000, ∃ z ∈ Finset.Icc y 8000, 5 * x * y * z = p * (x * y + x * z + y * z))).card : ℕ) : ℝ)

private theorem witnessMem {p : ℕ → Prop} {inst : DecidablePred p} {t : ℕ}
    (h : t ∈ Finset.Icc 3 200 ∧ p t) : t ∈ @Finset.filter ℕ p inst (Finset.Icc 3 200) :=
  (@Finset.mem_filter ℕ p inst _ _).mpr h

theorem target_bound : target_pred 45 := by
  unfold target_pred
  change ((45 : ℕ) : ℝ) ≤ (_ : ℝ)
  apply Nat.cast_le.mpr
  let P : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199}
  calc
    45 = P.card := by decide
    _ ≤ _ := Finset.card_le_card ?_
  intro p hp
  have cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 := by simpa only [P, Finset.mem_insert, Finset.mem_singleton] using hp
  refine witnessMem ?_
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 1, by norm_num [Finset.mem_Icc], 3, by norm_num [Finset.mem_Icc], 3, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 2, by norm_num [Finset.mem_Icc], 4, by norm_num [Finset.mem_Icc], 4, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 2, by norm_num [Finset.mem_Icc], 7, by norm_num [Finset.mem_Icc], 14, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 3, by norm_num [Finset.mem_Icc], 11, by norm_num [Finset.mem_Icc], 33, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 3, by norm_num [Finset.mem_Icc], 39, by norm_num [Finset.mem_Icc], 39, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 4, by norm_num [Finset.mem_Icc], 34, by norm_num [Finset.mem_Icc], 68, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 4, by norm_num [Finset.mem_Icc], 152, by norm_num [Finset.mem_Icc], 152, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 5, by norm_num [Finset.mem_Icc], 115, by norm_num [Finset.mem_Icc], 115, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 6, by norm_num [Finset.mem_Icc], 348, by norm_num [Finset.mem_Icc], 348, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 7, by norm_num [Finset.mem_Icc], 62, by norm_num [Finset.mem_Icc], 434, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 8, by norm_num [Finset.mem_Icc], 148, by norm_num [Finset.mem_Icc], 296, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 9, by norm_num [Finset.mem_Icc], 123, by norm_num [Finset.mem_Icc], 369, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 9, by norm_num [Finset.mem_Icc], 387, by norm_num [Finset.mem_Icc], 387, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 10, by norm_num [Finset.mem_Icc], 235, by norm_num [Finset.mem_Icc], 470, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 11, by norm_num [Finset.mem_Icc], 583, by norm_num [Finset.mem_Icc], 583, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 12, by norm_num [Finset.mem_Icc], 1416, by norm_num [Finset.mem_Icc], 1416, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 14, by norm_num [Finset.mem_Icc], 122, by norm_num [Finset.mem_Icc], 427, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 14, by norm_num [Finset.mem_Icc], 469, by norm_num [Finset.mem_Icc], 938, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 15, by norm_num [Finset.mem_Icc], 426, by norm_num [Finset.mem_Icc], 710, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 15, by norm_num [Finset.mem_Icc], 1095, by norm_num [Finset.mem_Icc], 1095, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 16, by norm_num [Finset.mem_Icc], 2528, by norm_num [Finset.mem_Icc], 2528, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 17, by norm_num [Finset.mem_Icc], 1411, by norm_num [Finset.mem_Icc], 1411, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 18, by norm_num [Finset.mem_Icc], 3204, by norm_num [Finset.mem_Icc], 3204, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 20, by norm_num [Finset.mem_Icc], 1164, by norm_num [Finset.mem_Icc], 1455, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 21, by norm_num [Finset.mem_Icc], 707, by norm_num [Finset.mem_Icc], 2121, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 21, by norm_num [Finset.mem_Icc], 2163, by norm_num [Finset.mem_Icc], 2163, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 22, by norm_num [Finset.mem_Icc], 1177, by norm_num [Finset.mem_Icc], 2354, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 22, by norm_num [Finset.mem_Icc], 4796, by norm_num [Finset.mem_Icc], 4796, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 23, by norm_num [Finset.mem_Icc], 2599, by norm_num [Finset.mem_Icc], 2599, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 26, by norm_num [Finset.mem_Icc], 1651, by norm_num [Finset.mem_Icc], 3302, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 27, by norm_num [Finset.mem_Icc], 1179, by norm_num [Finset.mem_Icc], 3537, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 28, by norm_num [Finset.mem_Icc], 1918, by norm_num [Finset.mem_Icc], 3836, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 28, by norm_num [Finset.mem_Icc], 7784, by norm_num [Finset.mem_Icc], 7784, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 31, by norm_num [Finset.mem_Icc], 930, by norm_num [Finset.mem_Icc], 4470, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 32, by norm_num [Finset.mem_Icc], 604, by norm_num [Finset.mem_Icc], 4832, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 32, by norm_num [Finset.mem_Icc], 2512, by norm_num [Finset.mem_Icc], 5024, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 33, by norm_num [Finset.mem_Icc], 5379, by norm_num [Finset.mem_Icc], 5379, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 34, by norm_num [Finset.mem_Icc], 2839, by norm_num [Finset.mem_Icc], 5678, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 35, by norm_num [Finset.mem_Icc], 6055, by norm_num [Finset.mem_Icc], 6055, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 37, by norm_num [Finset.mem_Icc], 1332, by norm_num [Finset.mem_Icc], 6444, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 39, by norm_num [Finset.mem_Icc], 543, by norm_num [Finset.mem_Icc], 7059, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 39, by norm_num [Finset.mem_Icc], 2483, by norm_num [Finset.mem_Icc], 7449, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 39, by norm_num [Finset.mem_Icc], 7527, by norm_num [Finset.mem_Icc], 7527, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 40, by norm_num [Finset.mem_Icc], 4728, by norm_num [Finset.mem_Icc], 5910, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 41, by norm_num [Finset.mem_Icc], 1640, by norm_num [Finset.mem_Icc], 7960, by norm_num [Finset.mem_Icc], by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
