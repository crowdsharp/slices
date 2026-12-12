import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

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

private theorem fermatComposite {p a : ℕ} (ha : 0 < a) (hap : a < p)
    (hpow : Nat.powMod a (p - 1) p ≠ 1 % p) : ¬ p.Prime := by
  intro hp
  letI : Fact p.Prime := ⟨hp⟩
  have hnonzero : (a : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff a p).mp h)
  apply hpow
  rw [Nat.powMod_def]
  exact (ZMod.natCast_eq_natCast_iff (a ^ (p - 1)) 1 p).mp
    (by simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.pow_card_sub_one_eq_one hnonzero)

private theorem comp1 : ¬ Nat.Prime 1 := by norm_num

private theorem comp4 : ¬ Nat.Prime 63 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp5 : ¬ Nat.Prime 159 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp7 : ¬ Nat.Prime 895 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp8 : ¬ Nat.Prime 2047 :=
  fermatComposite (a := 3) (by decide) (by decide) (by decide +kernel)

private theorem comp9 : ¬ Nat.Prime 4607 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp10 : ¬ Nat.Prime 10239 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp11 : ¬ Nat.Prime 22527 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp12 : ¬ Nat.Prime 49151 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp13 : ¬ Nat.Prime 106495 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp14 : ¬ Nat.Prime 229375 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp15 : ¬ Nat.Prime 491519 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp16 : ¬ Nat.Prime 1048575 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp17 : ¬ Nat.Prime 2228223 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp18 : ¬ Nat.Prime 4718591 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp19 : ¬ Nat.Prime 9961471 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

private theorem comp20 : ¬ Nat.Prime 20971519 :=
  fermatComposite (a := 2) (by decide) (by decide) (by decide +kernel)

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
