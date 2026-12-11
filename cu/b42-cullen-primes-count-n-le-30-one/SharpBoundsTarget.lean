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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b42-cullen-primes-count-n-le-30-one/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Cullen Primes #{1 ≤ n ≤ 30 : n·2^n + 1 Prime} ≤ C (Extreme Small-n Composite Run) (`|{1 <= n <= 30 : Prime(n * 2^n + 1)}| <= C  (5 -> sharp 1, only C_1 = 3 before C_141)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 30).filter (fun n => Nat.Prime (n * 2 ^ n + 1))).card : ℕ) : ℝ) ≤ C

private theorem fermatComposite {p : ℕ} {a : ZMod p} (ha : a ≠ 0)
    (hpow : a ^ (p - 1) ≠ 1) : ¬ p.Prime := by
  intro hp
  letI : Fact p.Prime := ⟨hp⟩
  exact hpow (ZMod.pow_card_sub_one_eq_one ha)

private theorem comp2 : ¬ Nat.Prime 9 := by
  apply fermatComposite (a := (2 : ZMod 9))
  · reduce_mod_char
    decide
  · change (2 : ZMod 9) ^ 8 ≠ 1
    reduce_mod_char
    decide

private theorem comp3 : ¬ Nat.Prime 25 := by
  apply fermatComposite (a := (2 : ZMod 25))
  · reduce_mod_char
    decide
  · change (2 : ZMod 25) ^ 24 ≠ 1
    reduce_mod_char
    decide

private theorem comp4 : ¬ Nat.Prime 65 := by
  apply fermatComposite (a := (2 : ZMod 65))
  · reduce_mod_char
    decide
  · change (2 : ZMod 65) ^ 64 ≠ 1
    reduce_mod_char
    decide

private theorem comp5 : ¬ Nat.Prime 161 := by
  apply fermatComposite (a := (2 : ZMod 161))
  · reduce_mod_char
    decide
  · change (2 : ZMod 161) ^ 160 ≠ 1
    reduce_mod_char
    decide

private theorem comp6 : ¬ Nat.Prime 385 := by
  apply fermatComposite (a := (2 : ZMod 385))
  · reduce_mod_char
    decide
  · change (2 : ZMod 385) ^ 384 ≠ 1
    reduce_mod_char
    decide

private theorem comp7 : ¬ Nat.Prime 897 := by
  apply fermatComposite (a := (2 : ZMod 897))
  · reduce_mod_char
    decide
  · change (2 : ZMod 897) ^ 896 ≠ 1
    reduce_mod_char
    decide

private theorem comp8 : ¬ Nat.Prime 2049 := by
  apply fermatComposite (a := (2 : ZMod 2049))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2049) ^ 2048 ≠ 1
    reduce_mod_char
    decide

private theorem comp9 : ¬ Nat.Prime 4609 := by
  apply fermatComposite (a := (2 : ZMod 4609))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4609) ^ 4608 ≠ 1
    reduce_mod_char
    decide

private theorem comp10 : ¬ Nat.Prime 10241 := by
  apply fermatComposite (a := (2 : ZMod 10241))
  · reduce_mod_char
    decide
  · change (2 : ZMod 10241) ^ 10240 ≠ 1
    reduce_mod_char
    decide

private theorem comp11 : ¬ Nat.Prime 22529 := by
  apply fermatComposite (a := (2 : ZMod 22529))
  · reduce_mod_char
    decide
  · change (2 : ZMod 22529) ^ 22528 ≠ 1
    reduce_mod_char
    decide

private theorem comp12 : ¬ Nat.Prime 49153 := by
  apply fermatComposite (a := (2 : ZMod 49153))
  · reduce_mod_char
    decide
  · change (2 : ZMod 49153) ^ 49152 ≠ 1
    reduce_mod_char
    decide

private theorem comp13 : ¬ Nat.Prime 106497 := by
  apply fermatComposite (a := (2 : ZMod 106497))
  · reduce_mod_char
    decide
  · change (2 : ZMod 106497) ^ 106496 ≠ 1
    reduce_mod_char
    decide

private theorem comp14 : ¬ Nat.Prime 229377 := by
  apply fermatComposite (a := (2 : ZMod 229377))
  · reduce_mod_char
    decide
  · change (2 : ZMod 229377) ^ 229376 ≠ 1
    reduce_mod_char
    decide

private theorem comp15 : ¬ Nat.Prime 491521 := by
  apply fermatComposite (a := (2 : ZMod 491521))
  · reduce_mod_char
    decide
  · change (2 : ZMod 491521) ^ 491520 ≠ 1
    reduce_mod_char
    decide

private theorem comp16 : ¬ Nat.Prime 1048577 := by
  apply fermatComposite (a := (2 : ZMod 1048577))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1048577) ^ 1048576 ≠ 1
    reduce_mod_char
    decide

private theorem comp17 : ¬ Nat.Prime 2228225 := by
  apply fermatComposite (a := (2 : ZMod 2228225))
  · reduce_mod_char
    decide
  · change (2 : ZMod 2228225) ^ 2228224 ≠ 1
    reduce_mod_char
    decide

private theorem comp18 : ¬ Nat.Prime 4718593 := by
  apply fermatComposite (a := (2 : ZMod 4718593))
  · reduce_mod_char
    decide
  · change (2 : ZMod 4718593) ^ 4718592 ≠ 1
    reduce_mod_char
    decide

private theorem comp19 : ¬ Nat.Prime 9961473 := by
  apply fermatComposite (a := (2 : ZMod 9961473))
  · reduce_mod_char
    decide
  · change (2 : ZMod 9961473) ^ 9961472 ≠ 1
    reduce_mod_char
    decide

private theorem comp20 : ¬ Nat.Prime 20971521 := by
  apply fermatComposite (a := (2 : ZMod 20971521))
  · reduce_mod_char
    decide
  · change (2 : ZMod 20971521) ^ 20971520 ≠ 1
    reduce_mod_char
    decide

private theorem comp21 : ¬ Nat.Prime 44040193 := by
  apply fermatComposite (a := (2 : ZMod 44040193))
  · reduce_mod_char
    decide
  · change (2 : ZMod 44040193) ^ 44040192 ≠ 1
    reduce_mod_char
    decide

private theorem comp22 : ¬ Nat.Prime 92274689 := by
  apply fermatComposite (a := (2 : ZMod 92274689))
  · reduce_mod_char
    decide
  · change (2 : ZMod 92274689) ^ 92274688 ≠ 1
    reduce_mod_char
    decide

private theorem comp23 : ¬ Nat.Prime 192937985 := by
  apply fermatComposite (a := (2 : ZMod 192937985))
  · reduce_mod_char
    decide
  · change (2 : ZMod 192937985) ^ 192937984 ≠ 1
    reduce_mod_char
    decide

private theorem comp24 : ¬ Nat.Prime 402653185 := by
  apply fermatComposite (a := (2 : ZMod 402653185))
  · reduce_mod_char
    decide
  · change (2 : ZMod 402653185) ^ 402653184 ≠ 1
    reduce_mod_char
    decide

private theorem comp25 : ¬ Nat.Prime 838860801 := by
  apply fermatComposite (a := (2 : ZMod 838860801))
  · reduce_mod_char
    decide
  · change (2 : ZMod 838860801) ^ 838860800 ≠ 1
    reduce_mod_char
    decide

private theorem comp26 : ¬ Nat.Prime 1744830465 := by
  apply fermatComposite (a := (2 : ZMod 1744830465))
  · reduce_mod_char
    decide
  · change (2 : ZMod 1744830465) ^ 1744830464 ≠ 1
    reduce_mod_char
    decide

private theorem comp27 : ¬ Nat.Prime 3623878657 := by
  apply fermatComposite (a := (2 : ZMod 3623878657))
  · reduce_mod_char
    decide
  · change (2 : ZMod 3623878657) ^ 3623878656 ≠ 1
    reduce_mod_char
    decide

private theorem comp28 : ¬ Nat.Prime 7516192769 := by
  apply fermatComposite (a := (2 : ZMod 7516192769))
  · reduce_mod_char
    decide
  · change (2 : ZMod 7516192769) ^ 7516192768 ≠ 1
    reduce_mod_char
    decide

private theorem comp29 : ¬ Nat.Prime 15569256449 := by
  apply fermatComposite (a := (2 : ZMod 15569256449))
  · reduce_mod_char
    decide
  · change (2 : ZMod 15569256449) ^ 15569256448 ≠ 1
    reduce_mod_char
    decide

private theorem comp30 : ¬ Nat.Prime 32212254721 := by
  apply fermatComposite (a := (2 : ZMod 32212254721))
  · reduce_mod_char
    decide
  · change (2 : ZMod 32212254721) ^ 32212254720 ≠ 1
    reduce_mod_char
    decide

theorem target_bound : target_pred (1) := by
  let hits : Finset ℕ := {1}
  have hsubset : hits ⊆ Finset.Icc 1 30 := by decide
  have hiff : ∀ n ∈ Finset.Icc 1 30, Nat.Prime (n * 2 ^ n + 1) ↔ n ∈ hits := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    interval_cases n
    · exact iff_of_true (by norm_num : Nat.Prime 3) (by decide)
    · exact iff_of_false comp2 (by decide)
    · exact iff_of_false comp3 (by decide)
    · exact iff_of_false comp4 (by decide)
    · exact iff_of_false comp5 (by decide)
    · exact iff_of_false comp6 (by decide)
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
    · exact iff_of_false comp21 (by decide)
    · exact iff_of_false comp22 (by decide)
    · exact iff_of_false comp23 (by decide)
    · exact iff_of_false comp24 (by decide)
    · exact iff_of_false comp25 (by decide)
    · exact iff_of_false comp26 (by decide)
    · exact iff_of_false comp27 (by decide)
    · exact iff_of_false comp28 (by decide)
    · exact iff_of_false comp29 (by decide)
    · exact iff_of_false comp30 (by decide)
  have hset : (Finset.Icc 1 30).filter (fun n => Nat.Prime (n * 2 ^ n + 1)) = hits := by
    ext n
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      exact (hiff n hn).mp hp
    · intro hn
      have hi := hsubset hn
      exact ⟨hi, (hiff n hi).mpr hn⟩
  have hsize : hits.card = 1 := by decide
  unfold target_pred
  rw [hset, hsize]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
