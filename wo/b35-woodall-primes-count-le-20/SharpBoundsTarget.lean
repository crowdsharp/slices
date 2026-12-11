import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wo/b35-woodall-primes-count-le-20/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Count of Exponents 1 ≤ n ≤ 20 Producing a Woodall Prime W_n = n · 2^n − 1 (`#{1 <= n <= 20 : Prime (n * 2^n - 1)} = C = 3  (n in {2, 3, 6})`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 20).filter (fun n => Nat.Prime (n * 2 ^ n - 1))).card : ℝ) = C

private theorem fermatComposite {p : ℕ} {a : ZMod p} (ha : a ≠ 0)
    (hpow : a ^ (p - 1) ≠ 1) : ¬ p.Prime := by
  intro hp
  letI : Fact p.Prime := ⟨hp⟩
  exact hpow (ZMod.pow_card_sub_one_eq_one ha)

private theorem comp1 : ¬ Nat.Prime 1 := by norm_num

private theorem comp4 : ¬ Nat.Prime 63 := by
  apply fermatComposite (a := (2 : ZMod 63))
  · reduce_mod_char
    decide
  · change (2 : ZMod 63) ^ 62 ≠ 1
    reduce_mod_char
    decide

private theorem comp5 : ¬ Nat.Prime 159 := by
  apply fermatComposite (a := (2 : ZMod 159))
  · reduce_mod_char
    decide
  · change (2 : ZMod 159) ^ 158 ≠ 1
    reduce_mod_char
    decide

private theorem comp7 : ¬ Nat.Prime 895 := by
  apply fermatComposite (a := (2 : ZMod 895))
  · reduce_mod_char
    decide
  · change (2 : ZMod 895) ^ 894 ≠ 1
    reduce_mod_char
    decide

private theorem comp8 : ¬ Nat.Prime 2047 := by
  apply fermatComposite (a := (3 : ZMod 2047))
  · reduce_mod_char
    decide
  · change (3 : ZMod 2047) ^ 2046 ≠ 1
    reduce_mod_char
    decide

private theorem comp9 : ¬ Nat.Prime 4607 := by
  apply fermatComposite (a := (2 : ZMod 4607))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4607) ^ 4606 ≠ 1
    reduce_mod_char
    decide

private theorem comp10 : ¬ Nat.Prime 10239 := by
  apply fermatComposite (a := (2 : ZMod 10239))
  · reduce_mod_char
    decide
  · change (2 : ZMod 10239) ^ 10238 ≠ 1
    reduce_mod_char
    decide

private theorem comp11 : ¬ Nat.Prime 22527 := by
  apply fermatComposite (a := (2 : ZMod 22527))
  · reduce_mod_char
    decide
  · change (2 : ZMod 22527) ^ 22526 ≠ 1
    reduce_mod_char
    decide

private theorem comp12 : ¬ Nat.Prime 49151 := by
  apply fermatComposite (a := (2 : ZMod 49151))
  · reduce_mod_char
    decide
  · change (2 : ZMod 49151) ^ 49150 ≠ 1
    reduce_mod_char
    decide

private theorem comp13 : ¬ Nat.Prime 106495 := by
  apply fermatComposite (a := (2 : ZMod 106495))
  · reduce_mod_char
    decide
  · change (2 : ZMod 106495) ^ 106494 ≠ 1
    reduce_mod_char
    decide

private theorem comp14 : ¬ Nat.Prime 229375 := by
  apply fermatComposite (a := (2 : ZMod 229375))
  · reduce_mod_char
    decide
  · change (2 : ZMod 229375) ^ 229374 ≠ 1
    reduce_mod_char
    decide

private theorem comp15 : ¬ Nat.Prime 491519 := by
  apply fermatComposite (a := (2 : ZMod 491519))
  · reduce_mod_char
    decide
  · change (2 : ZMod 491519) ^ 491518 ≠ 1
    reduce_mod_char
    decide

private theorem comp16 : ¬ Nat.Prime 1048575 := by
  apply fermatComposite (a := (2 : ZMod 1048575))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1048575) ^ 1048574 ≠ 1
    reduce_mod_char
    decide

private theorem comp17 : ¬ Nat.Prime 2228223 := by
  apply fermatComposite (a := (2 : ZMod 2228223))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2228223) ^ 2228222 ≠ 1
    reduce_mod_char
    decide

private theorem comp18 : ¬ Nat.Prime 4718591 := by
  apply fermatComposite (a := (2 : ZMod 4718591))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4718591) ^ 4718590 ≠ 1
    reduce_mod_char
    decide

private theorem comp19 : ¬ Nat.Prime 9961471 := by
  apply fermatComposite (a := (2 : ZMod 9961471))
  · reduce_mod_char
    decide
  · change (2 : ZMod 9961471) ^ 9961470 ≠ 1
    reduce_mod_char
    decide

private theorem comp20 : ¬ Nat.Prime 20971519 := by
  apply fermatComposite (a := (2 : ZMod 20971519))
  · reduce_mod_char
    decide
  · change (2 : ZMod 20971519) ^ 20971518 ≠ 1
    reduce_mod_char
    decide

theorem target_bound : target_pred (3) := by
  let hits : Finset ℕ := {2, 3, 6}
  have hsubset : hits ⊆ Finset.Icc 1 20 := by decide
  have hiff : ∀ n ∈ Finset.Icc 1 20, Nat.Prime (n * 2 ^ n - 1) ↔ n ∈ hits := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    interval_cases n
    · exact iff_of_false comp1 (by decide)
    · exact iff_of_true (by norm_num : Nat.Prime 7) (by decide)
    · exact iff_of_true (by norm_num : Nat.Prime 23) (by decide)
    · exact iff_of_false comp4 (by decide)
    · exact iff_of_false comp5 (by decide)
    · exact iff_of_true (by norm_num : Nat.Prime 383) (by decide)
    · exact iff_of_false comp7 (by decide)
    · exact iff_of_false comp8 (by decide)
    · exact iff_of_false comp9 (by decide)
    · exact iff_of_false comp10 (by decide)
    · exact iff_of_false comp11 (by decide)
    · exact iff_of_false comp12 (by decide)
    · exact iff_of_false comp13 (by decide)
    · exact iff_of_false comp14 (by decide)
    · exact iff_of_false comp15 (by decide)
    · exact iff_of_false comp16 (by decide)
    · exact iff_of_false comp17 (by decide)
    · exact iff_of_false comp18 (by decide)
    · exact iff_of_false comp19 (by decide)
    · exact iff_of_false comp20 (by decide)
  have hset : (Finset.Icc 1 20).filter (fun n => Nat.Prime (n * 2 ^ n - 1)) = hits := by
    ext n
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      exact (hiff n hn).mp hp
    · intro hn
      have hi := hsubset hn
      exact ⟨hi, (hiff n hi).mpr hn⟩
  have hsize : hits.card = 3 := by decide
  unfold target_pred
  rw [hset, hsize]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
