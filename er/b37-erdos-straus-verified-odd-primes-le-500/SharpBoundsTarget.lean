/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b37-erdos-straus-verified-odd-primes-le-500/ (exclude .lake/) -/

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

/-- Count of Odd Primes p ≤ 500 Admitting 4/p = 1/x + 1/y + 1/z With z ≤ 60,000: ≥ C (`|{3 <= p <= 500 prime : exists 1 <= x <= y <= z <= 60000, 4/p = 1/x + 1/y + 1/z}| >= C  (all 94 odd primes)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ ∃ x ∈ Finset.Icc 1 400, ∃ y ∈ Finset.Icc x 60000, ∃ z ∈ Finset.Icc y 60000, 4 * x * y * z = p * (x * y + x * z + y * z))).card : ℕ) : ℝ)

private theorem witnessMem {p : ℕ → Prop} {inst : DecidablePred p} {t : ℕ}
    (h : t ∈ Finset.Icc 3 500 ∧ p t) : t ∈ @Finset.filter ℕ p inst (Finset.Icc 3 500) :=
  (@Finset.mem_filter ℕ p inst _ _).mpr h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem target_bound : target_pred 94 := by
  unfold target_pred
  change ((94 : ℕ) : ℝ) ≤ (_ : ℝ)
  apply Nat.cast_le.mpr
  let P : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499}
  calc
    94 = P.card := by decide
    _ ≤ _ := Finset.card_le_card ?_
  intro p hp
  have cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨ p = 211 ∨ p = 223 ∨ p = 227 ∨ p = 229 ∨ p = 233 ∨ p = 239 ∨ p = 241 ∨ p = 251 ∨ p = 257 ∨ p = 263 ∨ p = 269 ∨ p = 271 ∨ p = 277 ∨ p = 281 ∨ p = 283 ∨ p = 293 ∨ p = 307 ∨ p = 311 ∨ p = 313 ∨ p = 317 ∨ p = 331 ∨ p = 337 ∨ p = 347 ∨ p = 349 ∨ p = 353 ∨ p = 359 ∨ p = 367 ∨ p = 373 ∨ p = 379 ∨ p = 383 ∨ p = 389 ∨ p = 397 ∨ p = 401 ∨ p = 409 ∨ p = 419 ∨ p = 421 ∨ p = 431 ∨ p = 433 ∨ p = 439 ∨ p = 443 ∨ p = 449 ∨ p = 457 ∨ p = 461 ∨ p = 463 ∨ p = 467 ∨ p = 479 ∨ p = 487 ∨ p = 491 ∨ p = 499 := by simpa only [P, Finset.mem_insert, Finset.mem_singleton] using hp
  refine witnessMem ?_
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 1, by norm_num [Finset.mem_Icc], 6, by norm_num [Finset.mem_Icc], 6, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 2, by norm_num [Finset.mem_Icc], 5, by norm_num [Finset.mem_Icc], 10, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 2, by norm_num [Finset.mem_Icc], 28, by norm_num [Finset.mem_Icc], 28, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 3, by norm_num [Finset.mem_Icc], 66, by norm_num [Finset.mem_Icc], 66, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 4, by norm_num [Finset.mem_Icc], 26, by norm_num [Finset.mem_Icc], 52, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 5, by norm_num [Finset.mem_Icc], 34, by norm_num [Finset.mem_Icc], 170, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 5, by norm_num [Finset.mem_Icc], 190, by norm_num [Finset.mem_Icc], 190, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 6, by norm_num [Finset.mem_Icc], 276, by norm_num [Finset.mem_Icc], 276, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 8, by norm_num [Finset.mem_Icc], 116, by norm_num [Finset.mem_Icc], 232, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 8, by norm_num [Finset.mem_Icc], 496, by norm_num [Finset.mem_Icc], 496, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 10, by norm_num [Finset.mem_Icc], 185, by norm_num [Finset.mem_Icc], 370, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 11, by norm_num [Finset.mem_Icc], 164, by norm_num [Finset.mem_Icc], 1804, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 11, by norm_num [Finset.mem_Icc], 946, by norm_num [Finset.mem_Icc], 946, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 12, by norm_num [Finset.mem_Icc], 1128, by norm_num [Finset.mem_Icc], 1128, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 14, by norm_num [Finset.mem_Icc], 371, by norm_num [Finset.mem_Icc], 742, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 15, by norm_num [Finset.mem_Icc], 1770, by norm_num [Finset.mem_Icc], 1770, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 16, by norm_num [Finset.mem_Icc], 488, by norm_num [Finset.mem_Icc], 976, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 17, by norm_num [Finset.mem_Icc], 2278, by norm_num [Finset.mem_Icc], 2278, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 18, by norm_num [Finset.mem_Icc], 2556, by norm_num [Finset.mem_Icc], 2556, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 20, by norm_num [Finset.mem_Icc], 292, by norm_num [Finset.mem_Icc], 730, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 20, by norm_num [Finset.mem_Icc], 3160, by norm_num [Finset.mem_Icc], 3160, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 21, by norm_num [Finset.mem_Icc], 3486, by norm_num [Finset.mem_Icc], 3486, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 23, by norm_num [Finset.mem_Icc], 712, by norm_num [Finset.mem_Icc], 16376, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 25, by norm_num [Finset.mem_Icc], 970, by norm_num [Finset.mem_Icc], 4850, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 26, by norm_num [Finset.mem_Icc], 1313, by norm_num [Finset.mem_Icc], 2626, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 26, by norm_num [Finset.mem_Icc], 5356, by norm_num [Finset.mem_Icc], 5356, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 27, by norm_num [Finset.mem_Icc], 5778, by norm_num [Finset.mem_Icc], 5778, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 28, by norm_num [Finset.mem_Icc], 1526, by norm_num [Finset.mem_Icc], 3052, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 29, by norm_num [Finset.mem_Icc], 1130, by norm_num [Finset.mem_Icc], 32770, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 32, by norm_num [Finset.mem_Icc], 8128, by norm_num [Finset.mem_Icc], 8128, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 33, by norm_num [Finset.mem_Icc], 8646, by norm_num [Finset.mem_Icc], 8646, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 35, by norm_num [Finset.mem_Icc], 2740, by norm_num [Finset.mem_Icc], 3836, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 35, by norm_num [Finset.mem_Icc], 9730, by norm_num [Finset.mem_Icc], 9730, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 38, by norm_num [Finset.mem_Icc], 2831, by norm_num [Finset.mem_Icc], 5662, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 38, by norm_num [Finset.mem_Icc], 11476, by norm_num [Finset.mem_Icc], 11476, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 40, by norm_num [Finset.mem_Icc], 3768, by norm_num [Finset.mem_Icc], 4710, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 41, by norm_num [Finset.mem_Icc], 13366, by norm_num [Finset.mem_Icc], 13366, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 42, by norm_num [Finset.mem_Icc], 14028, by norm_num [Finset.mem_Icc], 14028, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 44, by norm_num [Finset.mem_Icc], 3806, by norm_num [Finset.mem_Icc], 7612, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 45, by norm_num [Finset.mem_Icc], 16110, by norm_num [Finset.mem_Icc], 16110, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 46, by norm_num [Finset.mem_Icc], 4163, by norm_num [Finset.mem_Icc], 8326, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 48, by norm_num [Finset.mem_Icc], 18336, by norm_num [Finset.mem_Icc], 18336, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 50, by norm_num [Finset.mem_Icc], 1930, by norm_num [Finset.mem_Icc], 4825, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 50, by norm_num [Finset.mem_Icc], 4925, by norm_num [Finset.mem_Icc], 9850, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 50, by norm_num [Finset.mem_Icc], 19900, by norm_num [Finset.mem_Icc], 19900, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 53, by norm_num [Finset.mem_Icc], 22366, by norm_num [Finset.mem_Icc], 22366, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 56, by norm_num [Finset.mem_Icc], 24976, by norm_num [Finset.mem_Icc], 24976, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 57, by norm_num [Finset.mem_Icc], 25878, by norm_num [Finset.mem_Icc], 25878, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 58, by norm_num [Finset.mem_Icc], 6641, by norm_num [Finset.mem_Icc], 13282, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 60, by norm_num [Finset.mem_Icc], 3495, by norm_num [Finset.mem_Icc], 4660, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 60, by norm_num [Finset.mem_Icc], 28680, by norm_num [Finset.mem_Icc], 28680, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 63, by norm_num [Finset.mem_Icc], 1446, by norm_num [Finset.mem_Icc], 30366, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 63, by norm_num [Finset.mem_Icc], 31626, by norm_num [Finset.mem_Icc], 31626, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 65, by norm_num [Finset.mem_Icc], 7710, by norm_num [Finset.mem_Icc], 20046, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 66, by norm_num [Finset.mem_Icc], 34716, by norm_num [Finset.mem_Icc], 34716, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 68, by norm_num [Finset.mem_Icc], 9146, by norm_num [Finset.mem_Icc], 18292, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 68, by norm_num [Finset.mem_Icc], 36856, by norm_num [Finset.mem_Icc], 36856, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 70, by norm_num [Finset.mem_Icc], 11080, by norm_num [Finset.mem_Icc], 15512, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 72, by norm_num [Finset.mem_Icc], 5058, by norm_num [Finset.mem_Icc], 6744, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 71, by norm_num [Finset.mem_Icc], 40186, by norm_num [Finset.mem_Icc], 40186, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 74, by norm_num [Finset.mem_Icc], 10841, by norm_num [Finset.mem_Icc], 21682, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 77, by norm_num [Finset.mem_Icc], 47278, by norm_num [Finset.mem_Icc], 47278, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 78, by norm_num [Finset.mem_Icc], 48516, by norm_num [Finset.mem_Icc], 48516, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 80, by norm_num [Finset.mem_Icc], 5008, by norm_num [Finset.mem_Icc], 12520, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 80, by norm_num [Finset.mem_Icc], 15216, by norm_num [Finset.mem_Icc], 19020, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 83, by norm_num [Finset.mem_Icc], 54946, by norm_num [Finset.mem_Icc], 54946, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 85, by norm_num [Finset.mem_Icc], 11458, by norm_num [Finset.mem_Icc], 57290, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 88, by norm_num [Finset.mem_Icc], 8328, by norm_num [Finset.mem_Icc], 22902, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 88, by norm_num [Finset.mem_Icc], 15356, by norm_num [Finset.mem_Icc], 30712, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 90, by norm_num [Finset.mem_Icc], 7060, by norm_num [Finset.mem_Icc], 12708, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 91, by norm_num [Finset.mem_Icc], 10052, by norm_num [Finset.mem_Icc], 18668, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 93, by norm_num [Finset.mem_Icc], 8556, by norm_num [Finset.mem_Icc], 33764, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 94, by norm_num [Finset.mem_Icc], 17531, by norm_num [Finset.mem_Icc], 35062, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 96, by norm_num [Finset.mem_Icc], 12128, by norm_num [Finset.mem_Icc], 18192, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 97, by norm_num [Finset.mem_Icc], 9312, by norm_num [Finset.mem_Icc], 36768, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 98, by norm_num [Finset.mem_Icc], 19061, by norm_num [Finset.mem_Icc], 38122, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 100, by norm_num [Finset.mem_Icc], 23820, by norm_num [Finset.mem_Icc], 29775, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 102, by norm_num [Finset.mem_Icc], 6817, by norm_num [Finset.mem_Icc], 40902, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 104, by norm_num [Finset.mem_Icc], 9816, by norm_num [Finset.mem_Icc], 15951, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 106, by norm_num [Finset.mem_Icc], 11130, by norm_num [Finset.mem_Icc], 43995, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 106, by norm_num [Finset.mem_Icc], 22313, by norm_num [Finset.mem_Icc], 44626, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 109, by norm_num [Finset.mem_Icc], 11772, by norm_num [Finset.mem_Icc], 46548, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 110, by norm_num [Finset.mem_Icc], 12990, by norm_num [Finset.mem_Icc], 14289, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 111, by norm_num [Finset.mem_Icc], 12210, by norm_num [Finset.mem_Icc], 48290, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 112, by norm_num [Finset.mem_Icc], 18606, by norm_num [Finset.mem_Icc], 21264, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 114, by norm_num [Finset.mem_Icc], 8531, by norm_num [Finset.mem_Icc], 51186, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 117, by norm_num [Finset.mem_Icc], 8226, by norm_num [Finset.mem_Icc], 11882, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 116, by norm_num [Finset.mem_Icc], 26738, by norm_num [Finset.mem_Icc], 53476, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 117, by norm_num [Finset.mem_Icc], 13572, by norm_num [Finset.mem_Icc], 53708, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 118, by norm_num [Finset.mem_Icc], 13806, by norm_num [Finset.mem_Icc], 54639, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 121, by norm_num [Finset.mem_Icc], 14520, by norm_num [Finset.mem_Icc], 57480, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 123, by norm_num [Finset.mem_Icc], 15006, by norm_num [Finset.mem_Icc], 59414, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 126, by norm_num [Finset.mem_Icc], 8838, by norm_num [Finset.mem_Icc], 10311, by norm_num [Finset.mem_Icc], by decide⟩
  · exact ⟨by norm_num [Finset.mem_Icc], by norm_num, 126, by norm_num [Finset.mem_Icc], 20958, by norm_num [Finset.mem_Icc], 31437, by norm_num [Finset.mem_Icc], by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
