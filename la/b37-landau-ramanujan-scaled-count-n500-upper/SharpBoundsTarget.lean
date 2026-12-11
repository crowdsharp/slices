import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Scaled Sums-of-Two-Squares Count B(500) √(log 500) / 500 ≤ C (`B(500) * sqrt(log 500) / 500 <= C  (177 * sqrt(log 500) / 500 = 0.882491...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 500).filter (fun n => ∃ a ∈ Finset.Icc 0 23, ∃ b ∈ Finset.Icc 0 23, a ^ 2 + b ^ 2 = n)).card : ℝ) * Real.sqrt (Real.log 500)) ≤ C * 500

end SharpBounds

namespace SharpBounds
private theorem explicitFilterProperty (s : Finset ℕ) (P : ℕ → Prop)
    (d : DecidablePred P) (n : ℕ) (h : n ∈ @Finset.filter ℕ P d s) : n ∈ s ∧ P n :=
  (@Finset.mem_filter ℕ P d s n).mp h

private def sumsTable : Finset ℕ := ([1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 64, 65, 68, 72, 73, 74, 80, 81, 82, 85, 89, 90, 97, 98, 100, 101, 104, 106, 109, 113, 116, 117, 121, 122, 125, 128, 130, 136, 137, 144, 145, 146, 148, 149, 153, 157, 160, 162, 164, 169, 170, 173, 178, 180, 181, 185, 193, 194, 196, 197, 200, 202, 205, 208, 212, 218, 221, 225, 226, 229, 232, 233, 234, 241, 242, 244, 245, 250, 256, 257, 260, 261, 265, 269, 272, 274, 277, 281, 288, 289, 290, 292, 293, 296, 298, 305, 306, 313, 314, 317, 320, 324, 325, 328, 333, 337, 338, 340, 346, 349, 353, 356, 360, 361, 362, 365, 369, 370, 373, 377, 386, 388, 389, 392, 394, 397, 400, 401, 404, 405, 409, 410, 416, 421, 424, 425, 433, 436, 441, 442, 445, 449, 450, 452, 457, 458, 461, 464, 466, 468, 477, 481, 482, 484, 485, 488, 490, 493, 500] : List ℕ).toFinset

set_option maxHeartbeats 1600000 in
private theorem row0 :
    ∀ b : Fin 24, 1 ≤ 0^2 + b.val^2 → 0^2 + b.val^2 ≤ 500 →
      0^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row1 :
    ∀ b : Fin 24, 1 ≤ 1^2 + b.val^2 → 1^2 + b.val^2 ≤ 500 →
      1^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row2 :
    ∀ b : Fin 24, 1 ≤ 2^2 + b.val^2 → 2^2 + b.val^2 ≤ 500 →
      2^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row3 :
    ∀ b : Fin 24, 1 ≤ 3^2 + b.val^2 → 3^2 + b.val^2 ≤ 500 →
      3^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row4 :
    ∀ b : Fin 24, 1 ≤ 4^2 + b.val^2 → 4^2 + b.val^2 ≤ 500 →
      4^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row5 :
    ∀ b : Fin 24, 1 ≤ 5^2 + b.val^2 → 5^2 + b.val^2 ≤ 500 →
      5^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row6 :
    ∀ b : Fin 24, 1 ≤ 6^2 + b.val^2 → 6^2 + b.val^2 ≤ 500 →
      6^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row7 :
    ∀ b : Fin 24, 1 ≤ 7^2 + b.val^2 → 7^2 + b.val^2 ≤ 500 →
      7^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row8 :
    ∀ b : Fin 24, 1 ≤ 8^2 + b.val^2 → 8^2 + b.val^2 ≤ 500 →
      8^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row9 :
    ∀ b : Fin 24, 1 ≤ 9^2 + b.val^2 → 9^2 + b.val^2 ≤ 500 →
      9^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row10 :
    ∀ b : Fin 24, 1 ≤ 10^2 + b.val^2 → 10^2 + b.val^2 ≤ 500 →
      10^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row11 :
    ∀ b : Fin 24, 1 ≤ 11^2 + b.val^2 → 11^2 + b.val^2 ≤ 500 →
      11^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row12 :
    ∀ b : Fin 24, 1 ≤ 12^2 + b.val^2 → 12^2 + b.val^2 ≤ 500 →
      12^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row13 :
    ∀ b : Fin 24, 1 ≤ 13^2 + b.val^2 → 13^2 + b.val^2 ≤ 500 →
      13^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row14 :
    ∀ b : Fin 24, 1 ≤ 14^2 + b.val^2 → 14^2 + b.val^2 ≤ 500 →
      14^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row15 :
    ∀ b : Fin 24, 1 ≤ 15^2 + b.val^2 → 15^2 + b.val^2 ≤ 500 →
      15^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row16 :
    ∀ b : Fin 24, 1 ≤ 16^2 + b.val^2 → 16^2 + b.val^2 ≤ 500 →
      16^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row17 :
    ∀ b : Fin 24, 1 ≤ 17^2 + b.val^2 → 17^2 + b.val^2 ≤ 500 →
      17^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row18 :
    ∀ b : Fin 24, 1 ≤ 18^2 + b.val^2 → 18^2 + b.val^2 ≤ 500 →
      18^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row19 :
    ∀ b : Fin 24, 1 ≤ 19^2 + b.val^2 → 19^2 + b.val^2 ≤ 500 →
      19^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row20 :
    ∀ b : Fin 24, 1 ≤ 20^2 + b.val^2 → 20^2 + b.val^2 ≤ 500 →
      20^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row21 :
    ∀ b : Fin 24, 1 ≤ 21^2 + b.val^2 → 21^2 + b.val^2 ≤ 500 →
      21^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row22 :
    ∀ b : Fin 24, 1 ≤ 22^2 + b.val^2 → 22^2 + b.val^2 ≤ 500 →
      22^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem row23 :
    ∀ b : Fin 24, 1 ≤ 23^2 + b.val^2 → 23^2 + b.val^2 ≤ 500 →
      23^2 + b.val^2 ∈ sumsTable := by
  decide +kernel

private theorem countUpper :
    ((Finset.Icc 1 500).filter (fun n => ∃ a ∈ Finset.Icc 0 23,
      ∃ b ∈ Finset.Icc 0 23, a^2 + b^2 = n)).card ≤ 177 := by
  have hsub : (Finset.Icc 1 500).filter (fun n => ∃ a ∈ Finset.Icc 0 23,
      ∃ b ∈ Finset.Icc 0 23, a^2 + b^2 = n) ⊆ sumsTable := by
    intro n hn
    obtain ⟨hh,a,ha,b,hb,rfl⟩ := explicitFilterProperty _ _ _ _ hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hh
    have ha' : a ≤ 23 := by have h := (Finset.mem_Icc.mp ha).2; omega
    have hb' : b < 24 := by have h := (Finset.mem_Icc.mp hb).2; omega
    interval_cases a
    · exact row0 ⟨b,hb'⟩ hl hu
    · exact row1 ⟨b,hb'⟩ hl hu
    · exact row2 ⟨b,hb'⟩ hl hu
    · exact row3 ⟨b,hb'⟩ hl hu
    · exact row4 ⟨b,hb'⟩ hl hu
    · exact row5 ⟨b,hb'⟩ hl hu
    · exact row6 ⟨b,hb'⟩ hl hu
    · exact row7 ⟨b,hb'⟩ hl hu
    · exact row8 ⟨b,hb'⟩ hl hu
    · exact row9 ⟨b,hb'⟩ hl hu
    · exact row10 ⟨b,hb'⟩ hl hu
    · exact row11 ⟨b,hb'⟩ hl hu
    · exact row12 ⟨b,hb'⟩ hl hu
    · exact row13 ⟨b,hb'⟩ hl hu
    · exact row14 ⟨b,hb'⟩ hl hu
    · exact row15 ⟨b,hb'⟩ hl hu
    · exact row16 ⟨b,hb'⟩ hl hu
    · exact row17 ⟨b,hb'⟩ hl hu
    · exact row18 ⟨b,hb'⟩ hl hu
    · exact row19 ⟨b,hb'⟩ hl hu
    · exact row20 ⟨b,hb'⟩ hl hu
    · exact row21 ⟨b,hb'⟩ hl hu
    · exact row22 ⟨b,hb'⟩ hl hu
    · exact row23 ⟨b,hb'⟩ hl hu
  have hc : sumsTable.card = 177 := by decide +kernel
  rw [← hc]
  exact Finset.card_le_card hsub

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (882511/1000000 : ℝ) := by
  have hlog : Real.log 500 ≤ 9 * 0.6931471808 - 3/128 := by
    have he : (500 : ℝ) = 2^9 * (125/128) := by norm_num
    rw [he, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125/128 by norm_num)
    linarith [Real.log_two_lt_d9]
  have hp : 0 ≤ Real.log 500 := Real.log_nonneg (by norm_num)
  have hs : Real.sqrt (Real.log 500) ≤ ((882511/1000000 : ℝ) * 500) / 177 := by
    have hs' := Real.sq_sqrt hp
    have hz := Real.sqrt_nonneg (Real.log 500)
    by_contra! hb
    have hprod := mul_pos (sub_pos.mpr hb)
      (show 0 < Real.sqrt (Real.log 500) + ((882511/1000000 : ℝ) * 500) / 177 by positivity)
    nlinarith only [hprod,hs',hlog]
  have hc := (Nat.cast_le (α := ℝ)).2 countUpper
  unfold target_pred
  calc
    _ ≤ 177 * Real.sqrt (Real.log 500) := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
    _ ≤ (882511/1000000 : ℝ) * 500 := by linarith
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
