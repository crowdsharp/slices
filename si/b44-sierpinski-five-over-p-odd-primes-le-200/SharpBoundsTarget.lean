/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export: theorem target_bound : target_pred (<value_exact>) inside namespace SharpBounds.
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/b44-sierpinski-five-over-p-odd-primes-le-200/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Sierpiński 5/p Conjecture Verification Count #{3 ≤ p ≤ 200 Prime : 5/p = 1/x + 1/y + 1/z} ≥ C (All 45) (`|{3 <= p <= 200 prime : exists 1 <= x <= y <= z <= 8000, 5*x*y*z = p*(x*y + x*z + y*z)}| >= C  (40 -> sharp 45)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 200).filter (fun p => Nat.Prime p ∧ ∃ x ∈ Finset.Icc 1 8000, ∃ y ∈ Finset.Icc x 8000, ∃ z ∈ Finset.Icc y 8000, 5 * x * y * z = p * (x * y + x * z + y * z))).card : ℕ) : ℝ)

private theorem witnessMem {p : ℕ → Prop} {inst : DecidablePred p} {t : ℕ}
    (h : t ∈ Finset.Icc 3 200 ∧ p t) : t ∈ @Finset.filter ℕ p inst (Finset.Icc 3 200) :=
  (@Finset.mem_filter ℕ p inst _ _).mpr h

private theorem witnessAt (p x y z : ℕ) (hp : p.Prime)
    (h : 3 ≤ p ∧ p ≤ 200 ∧ 1 ≤ x ∧ x ≤ 8000 ∧ x ≤ y ∧ y ≤ 8000 ∧
      y ≤ z ∧ z ≤ 8000 ∧ 5 * x * y * z = p * (x * y + x * z + y * z)) :
    p ∈ Finset.Icc 3 200 ∧ p.Prime ∧ ∃ a ∈ Finset.Icc 1 8000,
      ∃ b ∈ Finset.Icc a 8000, ∃ c ∈ Finset.Icc b 8000,
        5 * a * b * c = p * (a * b + a * c + b * c) := by
  obtain ⟨ha, hb, hx, hx', hy, hy', hz, hz', he⟩ := h
  exact ⟨Finset.mem_Icc.mpr ⟨ha, hb⟩, hp, x, Finset.mem_Icc.mpr ⟨hx, hx'⟩,
    y, Finset.mem_Icc.mpr ⟨hy, hy'⟩, z, Finset.mem_Icc.mpr ⟨hz, hz'⟩, he⟩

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
  · exact witnessAt 3 1 3 3 (by norm_num) (by decide)
  · exact witnessAt 5 2 4 4 (by norm_num) (by decide)
  · exact witnessAt 7 2 7 14 (by norm_num) (by decide)
  · exact witnessAt 11 3 11 33 (by norm_num) (by decide)
  · exact witnessAt 13 3 39 39 (by norm_num) (by decide)
  · exact witnessAt 17 4 34 68 (by norm_num) (by decide)
  · exact witnessAt 19 4 152 152 (by norm_num) (by decide)
  · exact witnessAt 23 5 115 115 (by norm_num) (by decide)
  · exact witnessAt 29 6 348 348 (by norm_num) (by decide)
  · exact witnessAt 31 7 62 434 (by norm_num) (by decide)
  · exact witnessAt 37 8 148 296 (by norm_num) (by decide)
  · exact witnessAt 41 9 123 369 (by norm_num) (by decide)
  · exact witnessAt 43 9 387 387 (by norm_num) (by decide)
  · exact witnessAt 47 10 235 470 (by norm_num) (by decide)
  · exact witnessAt 53 11 583 583 (by norm_num) (by decide)
  · exact witnessAt 59 12 1416 1416 (by norm_num) (by decide)
  · exact witnessAt 61 14 122 427 (by norm_num) (by decide)
  · exact witnessAt 67 14 469 938 (by norm_num) (by decide)
  · exact witnessAt 71 15 426 710 (by norm_num) (by decide)
  · exact witnessAt 73 15 1095 1095 (by norm_num) (by decide)
  · exact witnessAt 79 16 2528 2528 (by norm_num) (by decide)
  · exact witnessAt 83 17 1411 1411 (by norm_num) (by decide)
  · exact witnessAt 89 18 3204 3204 (by norm_num) (by decide)
  · exact witnessAt 97 20 1164 1455 (by norm_num) (by decide)
  · exact witnessAt 101 21 707 2121 (by norm_num) (by decide)
  · exact witnessAt 103 21 2163 2163 (by norm_num) (by decide)
  · exact witnessAt 107 22 1177 2354 (by norm_num) (by decide)
  · exact witnessAt 109 22 4796 4796 (by norm_num) (by decide)
  · exact witnessAt 113 23 2599 2599 (by norm_num) (by decide)
  · exact witnessAt 127 26 1651 3302 (by norm_num) (by decide)
  · exact witnessAt 131 27 1179 3537 (by norm_num) (by decide)
  · exact witnessAt 137 28 1918 3836 (by norm_num) (by decide)
  · exact witnessAt 139 28 7784 7784 (by norm_num) (by decide)
  · exact witnessAt 149 31 930 4470 (by norm_num) (by decide)
  · exact witnessAt 151 32 604 4832 (by norm_num) (by decide)
  · exact witnessAt 157 32 2512 5024 (by norm_num) (by decide)
  · exact witnessAt 163 33 5379 5379 (by norm_num) (by decide)
  · exact witnessAt 167 34 2839 5678 (by norm_num) (by decide)
  · exact witnessAt 173 35 6055 6055 (by norm_num) (by decide)
  · exact witnessAt 179 37 1332 6444 (by norm_num) (by decide)
  · exact witnessAt 181 39 543 7059 (by norm_num) (by decide)
  · exact witnessAt 191 39 2483 7449 (by norm_num) (by decide)
  · exact witnessAt 193 39 7527 7527 (by norm_num) (by decide)
  · exact witnessAt 197 40 4728 5910 (by norm_num) (by decide)
  · exact witnessAt 199 41 1640 7960 (by norm_num) (by decide)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
