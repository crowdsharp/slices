import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.Nodup
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum.Prime

/- @donor: finite-prime-counting-by-trial-division | Certifies prime counts using a kernel-reducible list and bounded trial division. -/
namespace FinitePrimeCount

def primeTest (r p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (min r p)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem primeTest_iff {r p : ℕ} (hpr : p < r * r) : primeTest r p = true ↔ Nat.Prime p := by
  constructor
  · intro h
    obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
    have hmin : 2 ≤ p := of_decide_eq_true hp
    refine Nat.prime_def_le_sqrt.mpr ⟨hmin, ?_⟩
    intro d hd2 hdp hdiv
    have hrange : d < min r p := lt_min (lt_of_le_of_lt hdp (Nat.sqrt_lt.mpr hpr))
      (lt_of_le_of_lt hdp (Nat.sqrt_lt_self (by omega)))
    have htest := List.all_eq_true.mp hd d (List.mem_range.mpr hrange)
    rcases of_decide_eq_true htest with hsmall | hmod
    · exact (Nat.not_lt_of_ge hd2) hsmall
    · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)
  · intro hprime
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hprime.two_le, List.all_eq_true.mpr ?_⟩
    intro d hd
    have hdp := (lt_min_iff.mp (List.mem_range.mp hd)).2
    by_cases h₂ : d < 2
    · exact decide_eq_true (Or.inl h₂)
    · exact decide_eq_true (Or.inr (fun hmod =>
        (Nat.prime_def_lt'.mp hprime).2 d (Nat.le_of_not_gt h₂) hdp
          (Nat.dvd_of_mod_eq_zero hmod)))

def values (r n : ℕ) : List ℕ := (List.range (n + 1)).filter (primeTest r)

theorem values_eq_primesLE {r n : ℕ} (hn : n < r * r) :
    (values r n).toFinset = Nat.primesLE n := by
  ext p
  rw [values, List.mem_toFinset, List.mem_filter, List.mem_range, Nat.lt_succ_iff, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (primeTest_iff (hp.trans_lt hn)).mp hprime⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (primeTest_iff (hp.trans_lt hn)).mpr hprime⟩

theorem count_correct {r n : ℕ} (hn : n < r * r) : Nat.primeCounting n = (values r n).length := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← values_eq_primesLE hn]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

example : Nat.primeCounting 30 = 10 := (count_correct (r := 6) (by decide)).trans rfl

end FinitePrimeCount
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under du/b42-dusart-nth-prime-lower-margin-n100/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Minimum Dusart Universal Lower Margin min_{2 ≤ n ≤ 100} (p_n − n(ln n + ln ln n − 1)) ≥ C (`min_{2 <= n <= 100} (p_n - n * (ln(n) + ln(ln(n)) - 1)) >= C  (3 -> sharp 4.1482855... at n = 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ (Finset.Icc 2 550).filter Nat.Prime, (let n := ((Finset.Icc 2 p).filter Nat.Prime).card; 2 ≤ n ∧ n ≤ 100 → C ≤ (p : ℝ) - (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1))

private theorem countIcc (p : ℕ) :
    ((Finset.Icc 2 p).filter Nat.Prime).card = Nat.primeCounting p := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext t
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_, ht⟩, hp⟩ => ⟨ht, hp⟩, fun ⟨ht, hp⟩ => ⟨⟨hp.two_le, ht⟩, hp⟩⟩

private theorem primeLeOfCount {p q : ℕ} (hp : p.Prime)
    (hc : Nat.primeCounting p ≤ Nat.primeCounting q) : p ≤ q := by
  by_contra! hqp
  have hin : p ∈ Nat.primesLE p := Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩
  have hout : p ∉ Nat.primesLE q := fun h => (not_le_of_gt hqp) (Nat.mem_primesLE.mp h).1
  have hsub : Nat.primesLE q ⊂ Nat.primesLE p :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primesLE_mono hqp.le, fun h => hout (h.symm ▸ hin)⟩
  have hcard := Finset.card_lt_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  omega

private theorem fromBlock {a m n p q : ℕ} {u v : ℝ}
    (ha : a ≤ n) (hm : n ≤ m) (hn0 : 0 < (n : ℝ)) (hq : q.Prime)
    (hc : Nat.primeCounting p = n) (hqCount : Nat.primeCounting q = a)
    (hu : Real.log m ≤ u) (hv : Real.log u ≤ v) (hln : 0 < Real.log n)
    (hbound : (4148285/1000000 : ℝ) + max ((a : ℝ) * (u + v - 1)) ((m : ℝ) * (u + v - 1)) ≤ q) :
    (4148285/1000000 : ℝ) ≤ (p : ℝ) - (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1) := by
  have hpq : (q : ℝ) ≤ p := by exact_mod_cast primeLeOfCount (q := p) hq (by omega)
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
  have han : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hlog : Real.log n ≤ u := (Real.log_le_log hn0 hnm).trans hu
  have hloglog : Real.log (Real.log n) ≤ v := (Real.log_le_log hln hlog).trans hv
  have hterm : (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1) ≤ n * (u + v - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog, hloglog]) hn0.le
  have hmax : (n : ℝ) * (u + v - 1) ≤ max ((a : ℝ) * (u + v - 1)) ((m : ℝ) * (u + v - 1)) := by
    by_cases hs : 0 ≤ u + v - 1
    · exact (mul_le_mul_of_nonneg_right hnm hs).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right han (le_of_not_ge hs)).trans (le_max_left _ _)
  linarith only [hterm.trans hmax, hbound, hpq]

set_option maxRecDepth 4096 in
private theorem countAt2 : Nat.primeCounting 3 = 2 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper2 : (693147191 / 1000000000 : ℝ) ≥ Real.log (2 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (0 / 4 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 4 : ℝ)) / (1 - (0 / 4 : ℝ)) =
    (2 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper2 : (-366512895 / 1000000000 : ℝ) ≥ Real.log (693147191 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (386294382 / 2386294382 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (386294382 / 2386294382 : ℝ)) / (1 - (386294382 / 2386294382 : ℝ)) =
    2 * (693147191 / 1000000000 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt3 : Nat.primeCounting 5 = 3 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper3 : (1098612299 / 1000000000 : ℝ) ≥ Real.log (3 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) =
    (3 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper3 : (94047848 / 1000000000 : ℝ) ≥ Real.log (1098612299 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (98612299 / 2098612299 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (98612299 / 2098612299 : ℝ)) / (1 - (98612299 / 2098612299 : ℝ)) =
    (1098612299 / 1000000000 : ℝ) / 2 ^ 0 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt4 : Nat.primeCounting 7 = 4 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper4 : (1386294372 / 1000000000 : ℝ) ≥ Real.log (4 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (0 / 8 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 8 : ℝ)) / (1 - (0 / 8 : ℝ)) =
    (4 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper4 : (326634278 / 1000000000 : ℝ) ≥ Real.log (1386294372 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (386294372 / 2386294372 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (386294372 / 2386294372 : ℝ)) / (1 - (386294372 / 2386294372 : ℝ)) =
    (1386294372 / 1000000000 : ℝ) / 2 ^ 0 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt5 : Nat.primeCounting 11 = 5 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper5 : (1609437923 / 1000000000 : ℝ) ≥ Real.log (5 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) =
    (5 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper5 : (475885012 / 1000000000 : ℝ) ≥ Real.log (1609437923 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (609437923 / 2609437923 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (609437923 / 2609437923 : ℝ)) / (1 - (609437923 / 2609437923 : ℝ)) =
    (1609437923 / 1000000000 : ℝ) / 2 ^ 0 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt6 : Nat.primeCounting 13 = 6 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper6 : (1791759480 / 1000000000 : ℝ) ≥ Real.log (6 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (2 / 10 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 10 : ℝ)) / (1 - (2 / 10 : ℝ)) =
    (6 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper6 : (583198097 / 1000000000 : ℝ) ≥ Real.log (1791759480 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (791759480 / 2791759480 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (791759480 / 2791759480 : ℝ)) / (1 - (791759480 / 2791759480 : ℝ)) =
    (1791759480 / 1000000000 : ℝ) / 2 ^ 0 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt7 : Nat.primeCounting 17 = 7 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper7 : (1945910160 / 1000000000 : ℝ) ≥ Real.log (7 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (3 / 11 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 11 : ℝ)) / (1 - (3 / 11 : ℝ)) =
    (7 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper7 : (665729827 / 1000000000 : ℝ) ≥ Real.log (1945910160 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (945910160 / 2945910160 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (945910160 / 2945910160 : ℝ)) / (1 - (945910160 / 2945910160 : ℝ)) =
    (1945910160 / 1000000000 : ℝ) / 2 ^ 0 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt8 : Nat.primeCounting 19 = 8 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper8 : (2079441552 / 1000000000 : ℝ) ≥ Real.log (8 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (0 / 16 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 16 : ℝ)) / (1 - (0 / 16 : ℝ)) =
    (8 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper8 : (732099384 / 1000000000 : ℝ) ≥ Real.log (2079441552 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (79441552 / 4079441552 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (79441552 / 4079441552 : ℝ)) / (1 - (79441552 / 4079441552 : ℝ)) =
    (2079441552 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt9 : Nat.primeCounting 23 = 9 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper9 : (2197224588 / 1000000000 : ℝ) ≥ Real.log (9 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 17 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1 / 17 : ℝ)) / (1 - (1 / 17 : ℝ)) =
    (9 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper9 : (787195024 / 1000000000 : ℝ) ≥ Real.log (2197224588 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (197224588 / 4197224588 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (197224588 / 4197224588 : ℝ)) / (1 - (197224588 / 4197224588 : ℝ)) =
    (2197224588 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt10 : Nat.primeCounting 29 = 10 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper10 : (2302585103 / 1000000000 : ℝ) ≥ Real.log (10 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (2 / 18 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 18 : ℝ)) / (1 - (2 / 18 : ℝ)) =
    (10 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper10 : (834032460 / 1000000000 : ℝ) ≥ Real.log (2302585103 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (302585103 / 4302585103 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (302585103 / 4302585103 : ℝ)) / (1 - (302585103 / 4302585103 : ℝ)) =
    (2302585103 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt11 : Nat.primeCounting 31 = 11 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper11 : (2397895283 / 1000000000 : ℝ) ≥ Real.log (11 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (3 / 19 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 19 : ℝ)) / (1 - (3 / 19 : ℝ)) =
    (11 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper11 : (874591398 / 1000000000 : ℝ) ≥ Real.log (2397895283 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (397895283 / 4397895283 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (397895283 / 4397895283 : ℝ)) / (1 - (397895283 / 4397895283 : ℝ)) =
    (2397895283 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt12 : Nat.primeCounting 37 = 12 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper13 : (2564949368 / 1000000000 : ℝ) ≥ Real.log (13 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (5 / 21 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 21 : ℝ)) / (1 - (5 / 21 : ℝ)) =
    (13 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper13 : (941938749 / 1000000000 : ℝ) ≥ Real.log (2564949368 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (564949368 / 4564949368 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (564949368 / 4564949368 : ℝ)) / (1 - (564949368 / 4564949368 : ℝ)) =
    (2564949368 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt14 : Nat.primeCounting 43 = 14 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper14 : (2639057340 / 1000000000 : ℝ) ≥ Real.log (14 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (6 / 22 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (6 / 22 : ℝ)) / (1 - (6 / 22 : ℝ)) =
    (14 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper14 : (970421796 / 1000000000 : ℝ) ≥ Real.log (2639057340 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (639057340 / 4639057340 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (639057340 / 4639057340 : ℝ)) / (1 - (639057340 / 4639057340 : ℝ)) =
    (2639057340 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt15 : Nat.primeCounting 47 = 15 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper15 : (2708050212 / 1000000000 : ℝ) ≥ Real.log (15 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (7 / 23 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7 / 23 : ℝ)) / (1 - (7 / 23 : ℝ)) =
    (15 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper15 : (996228907 / 1000000000 : ℝ) ≥ Real.log (2708050212 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (708050212 / 4708050212 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (708050212 / 4708050212 : ℝ)) / (1 - (708050212 / 4708050212 : ℝ)) =
    (2708050212 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt16 : Nat.primeCounting 53 = 16 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper16 : (2772588733 / 1000000000 : ℝ) ≥ Real.log (16 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (0 / 32 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 32 : ℝ)) / (1 - (0 / 32 : ℝ)) =
    (16 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper16 : (1019781455 / 1000000000 : ℝ) ≥ Real.log (2772588733 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (772588733 / 4772588733 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (772588733 / 4772588733 : ℝ)) / (1 - (772588733 / 4772588733 : ℝ)) =
    (2772588733 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt17 : Nat.primeCounting 59 = 17 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper18 : (2890371768 / 1000000000 : ℝ) ≥ Real.log (18 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (2 / 34 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 34 : ℝ)) / (1 - (2 / 34 : ℝ)) =
    (18 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper18 : (1061385144 / 1000000000 : ℝ) ≥ Real.log (2890371768 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (890371768 / 4890371768 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (890371768 / 4890371768 : ℝ)) / (1 - (890371768 / 4890371768 : ℝ)) =
    (2890371768 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt19 : Nat.primeCounting 67 = 19 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper20 : (2995732284 / 1000000000 : ℝ) ≥ Real.log (20 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (4 / 36 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (4 / 36 : ℝ)) / (1 - (4 / 36 : ℝ)) =
    (20 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper20 : (1097188714 / 1000000000 : ℝ) ≥ Real.log (2995732284 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (995732284 / 4995732284 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (995732284 / 4995732284 : ℝ)) / (1 - (995732284 / 4995732284 : ℝ)) =
    (2995732284 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt21 : Nat.primeCounting 73 = 21 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper21 : (3044522448 / 1000000000 : ℝ) ≥ Real.log (21 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (5 / 37 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 37 : ℝ)) / (1 - (5 / 37 : ℝ)) =
    (21 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper21 : (1113344068 / 1000000000 : ℝ) ≥ Real.log (3044522448 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1044522448 / 5044522448 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1044522448 / 5044522448 : ℝ)) / (1 - (1044522448 / 5044522448 : ℝ)) =
    (3044522448 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt22 : Nat.primeCounting 79 = 22 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper22 : (3091042464 / 1000000000 : ℝ) ≥ Real.log (22 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (6 / 38 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (6 / 38 : ℝ)) / (1 - (6 / 38 : ℝ)) =
    (22 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper22 : (1128508412 / 1000000000 : ℝ) ≥ Real.log (3091042464 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1091042464 / 5091042464 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1091042464 / 5091042464 : ℝ)) / (1 - (1091042464 / 5091042464 : ℝ)) =
    (3091042464 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt23 : Nat.primeCounting 83 = 23 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper23 : (3135494226 / 1000000000 : ℝ) ≥ Real.log (23 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (7 / 39 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7 / 39 : ℝ)) / (1 - (7 / 39 : ℝ)) =
    (23 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper23 : (1142786820 / 1000000000 : ℝ) ≥ Real.log (3135494226 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1135494226 / 5135494226 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1135494226 / 5135494226 : ℝ)) / (1 - (1135494226 / 5135494226 : ℝ)) =
    (3135494226 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt24 : Nat.primeCounting 89 = 24 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper25 : (3218875835 / 1000000000 : ℝ) ≥ Real.log (25 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (9 / 41 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (9 / 41 : ℝ)) / (1 - (9 / 41 : ℝ)) =
    (25 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper25 : (1169032190 / 1000000000 : ℝ) ≥ Real.log (3218875835 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1218875835 / 5218875835 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1218875835 / 5218875835 : ℝ)) / (1 - (1218875835 / 5218875835 : ℝ)) =
    (3218875835 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt26 : Nat.primeCounting 101 = 26 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper27 : (3295836877 / 1000000000 : ℝ) ≥ Real.log (27 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (11 / 43 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 43 : ℝ)) / (1 - (11 / 43 : ℝ)) =
    (27 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper27 : (1192660130 / 1000000000 : ℝ) ≥ Real.log (3295836877 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1295836877 / 5295836877 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1295836877 / 5295836877 : ℝ)) / (1 - (1295836877 / 5295836877 : ℝ)) =
    (3295836877 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt28 : Nat.primeCounting 107 = 28 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper28 : (3332204521 / 1000000000 : ℝ) ≥ Real.log (28 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (12 / 44 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (12 / 44 : ℝ)) / (1 - (12 / 44 : ℝ)) =
    (28 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper28 : (1203634114 / 1000000000 : ℝ) ≥ Real.log (3332204521 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1332204521 / 5332204521 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1332204521 / 5332204521 : ℝ)) / (1 - (1332204521 / 5332204521 : ℝ)) =
    (3332204521 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt29 : Nat.primeCounting 109 = 29 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper29 : (3367295840 / 1000000000 : ℝ) ≥ Real.log (29 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (13 / 45 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (13 / 45 : ℝ)) / (1 - (13 / 45 : ℝ)) =
    (29 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper29 : (1214110011 / 1000000000 : ℝ) ≥ Real.log (3367295840 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1367295840 / 5367295840 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1367295840 / 5367295840 : ℝ)) / (1 - (1367295840 / 5367295840 : ℝ)) =
    (3367295840 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt30 : Nat.primeCounting 113 = 30 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper30 : (3401197392 / 1000000000 : ℝ) ≥ Real.log (30 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (14 / 46 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (14 / 46 : ℝ)) / (1 - (14 / 46 : ℝ)) =
    (30 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper30 : (1224127554 / 1000000000 : ℝ) ≥ Real.log (3401197392 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1401197392 / 5401197392 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1401197392 / 5401197392 : ℝ)) / (1 - (1401197392 / 5401197392 : ℝ)) =
    (3401197392 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt31 : Nat.primeCounting 127 = 31 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper32 : (3465735913 / 1000000000 : ℝ) ≥ Real.log (32 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (0 / 64 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 64 : ℝ)) / (1 - (0 / 64 : ℝ)) =
    (32 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper32 : (1242925005 / 1000000000 : ℝ) ≥ Real.log (3465735913 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1465735913 / 5465735913 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1465735913 / 5465735913 : ℝ)) / (1 - (1465735913 / 5465735913 : ℝ)) =
    (3465735913 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt33 : Nat.primeCounting 137 = 33 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper34 : (3526360535 / 1000000000 : ℝ) ≥ Real.log (34 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (2 / 66 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 66 : ℝ)) / (1 - (2 / 66 : ℝ)) =
    (34 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper34 : (1260266340 / 1000000000 : ℝ) ≥ Real.log (3526360535 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1526360535 / 5526360535 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1526360535 / 5526360535 : ℝ)) / (1 - (1526360535 / 5526360535 : ℝ)) =
    (3526360535 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt35 : Nat.primeCounting 149 = 35 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper37 : (3610917923 / 1000000000 : ℝ) ≥ Real.log (37 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (5 / 69 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 69 : ℝ)) / (1 - (5 / 69 : ℝ)) =
    (37 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper37 : (1283962023 / 1000000000 : ℝ) ≥ Real.log (3610917923 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1610917923 / 5610917923 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1610917923 / 5610917923 : ℝ)) / (1 - (1610917923 / 5610917923 : ℝ)) =
    (3610917923 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt38 : Nat.primeCounting 163 = 38 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper39 : (3663561657 / 1000000000 : ℝ) ≥ Real.log (39 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (7 / 71 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7 / 71 : ℝ)) / (1 - (7 / 71 : ℝ)) =
    (39 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper39 : (1298435815 / 1000000000 : ℝ) ≥ Real.log (3663561657 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1663561657 / 5663561657 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1663561657 / 5663561657 : ℝ)) / (1 - (1663561657 / 5663561657 : ℝ)) =
    (3663561657 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt40 : Nat.primeCounting 173 = 40 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper41 : (3713572077 / 1000000000 : ℝ) ≥ Real.log (41 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (9 / 73 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (9 / 73 : ℝ)) / (1 - (9 / 73 : ℝ)) =
    (41 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper41 : (1311994248 / 1000000000 : ℝ) ≥ Real.log (3713572077 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1713572077 / 5713572077 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1713572077 / 5713572077 : ℝ)) / (1 - (1713572077 / 5713572077 : ℝ)) =
    (3713572077 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt42 : Nat.primeCounting 181 = 42 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper43 : (3761200126 / 1000000000 : ℝ) ≥ Real.log (43 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (11 / 75 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 75 : ℝ)) / (1 - (11 / 75 : ℝ)) =
    (43 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper43 : (1324738099 / 1000000000 : ℝ) ≥ Real.log (3761200126 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1761200126 / 5761200126 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1761200126 / 5761200126 : ℝ)) / (1 - (1761200126 / 5761200126 : ℝ)) =
    (3761200126 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt44 : Nat.primeCounting 193 = 44 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper45 : (3806662500 / 1000000000 : ℝ) ≥ Real.log (45 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (13 / 77 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (13 / 77 : ℝ)) / (1 - (13 / 77 : ℝ)) =
    (45 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper45 : (1336752831 / 1000000000 : ℝ) ≥ Real.log (3806662500 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1806662500 / 5806662500 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1806662500 / 5806662500 : ℝ)) / (1 - (1806662500 / 5806662500 : ℝ)) =
    (3806662500 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt46 : Nat.primeCounting 199 = 46 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper46 : (3828641407 / 1000000000 : ℝ) ≥ Real.log (46 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (14 / 78 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (14 / 78 : ℝ)) / (1 - (14 / 78 : ℝ)) =
    (46 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper46 : (1342510027 / 1000000000 : ℝ) ≥ Real.log (3828641407 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1828641407 / 5828641407 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1828641407 / 5828641407 : ℝ)) / (1 - (1828641407 / 5828641407 : ℝ)) =
    (3828641407 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt47 : Nat.primeCounting 211 = 47 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper48 : (3871201021 / 1000000000 : ℝ) ≥ Real.log (48 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (16 / 80 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (16 / 80 : ℝ)) / (1 - (16 / 80 : ℝ)) =
    (48 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper48 : (1353564811 / 1000000000 : ℝ) ≥ Real.log (3871201021 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1871201021 / 5871201021 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1871201021 / 5871201021 : ℝ)) / (1 - (1871201021 / 5871201021 : ℝ)) =
    (3871201021 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt49 : Nat.primeCounting 227 = 49 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper51 : (3931825643 / 1000000000 : ℝ) ≥ Real.log (51 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (19 / 83 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (19 / 83 : ℝ)) / (1 - (19 / 83 : ℝ)) =
    (51 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper51 : (1369103869 / 1000000000 : ℝ) ≥ Real.log (3931825643 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1931825643 / 5931825643 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1931825643 / 5931825643 : ℝ)) / (1 - (1931825643 / 5931825643 : ℝ)) =
    (3931825643 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt52 : Nat.primeCounting 239 = 52 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper53 : (3970291924 / 1000000000 : ℝ) ≥ Real.log (53 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (21 / 85 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (21 / 85 : ℝ)) / (1 - (21 / 85 : ℝ)) =
    (53 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper53 : (1378839635 / 1000000000 : ℝ) ≥ Real.log (3970291924 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1970291924 / 5970291924 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1970291924 / 5970291924 : ℝ)) / (1 - (1970291924 / 5970291924 : ℝ)) =
    (3970291924 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt54 : Nat.primeCounting 251 = 54 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper55 : (4007333196 / 1000000000 : ℝ) ≥ Real.log (55 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (23 / 87 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (23 / 87 : ℝ)) / (1 - (23 / 87 : ℝ)) =
    (55 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper55 : (1388125992 / 1000000000 : ℝ) ≥ Real.log (4007333196 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (7333196 / 8007333196 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7333196 / 8007333196 : ℝ)) / (1 - (7333196 / 8007333196 : ℝ)) =
    (4007333196 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt56 : Nat.primeCounting 263 = 56 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper58 : (4060443021 / 1000000000 : ℝ) ≥ Real.log (58 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (26 / 90 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (26 / 90 : ℝ)) / (1 - (26 / 90 : ℝ)) =
    (58 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper58 : (1401292097 / 1000000000 : ℝ) ≥ Real.log (4060443021 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (60443021 / 8060443021 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (60443021 / 8060443021 : ℝ)) / (1 - (60443021 / 8060443021 : ℝ)) =
    (4060443021 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt59 : Nat.primeCounting 277 = 59 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper60 : (4094344573 / 1000000000 : ℝ) ≥ Real.log (60 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (28 / 92 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (28 / 92 : ℝ)) / (1 - (28 / 92 : ℝ)) =
    (60 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper60 : (1409606660 / 1000000000 : ℝ) ≥ Real.log (4094344573 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (94344573 / 8094344573 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (94344573 / 8094344573 : ℝ)) / (1 - (94344573 / 8094344573 : ℝ)) =
    (4094344573 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt61 : Nat.primeCounting 283 = 61 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper61 : (4110873875 / 1000000000 : ℝ) ≥ Real.log (61 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (29 / 93 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (29 / 93 : ℝ)) / (1 - (29 / 93 : ℝ)) =
    (61 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper61 : (1413635638 / 1000000000 : ℝ) ≥ Real.log (4110873875 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (110873875 / 8110873875 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (110873875 / 8110873875 : ℝ)) / (1 - (110873875 / 8110873875 : ℝ)) =
    (4110873875 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt62 : Nat.primeCounting 293 = 62 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper63 : (4143134737 / 1000000000 : ℝ) ≥ Real.log (63 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (31 / 95 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (31 / 95 : ℝ)) / (1 - (31 / 95 : ℝ)) =
    (63 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper63 : (1421452695 / 1000000000 : ℝ) ≥ Real.log (4143134737 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (143134737 / 8143134737 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (143134737 / 8143134737 : ℝ)) / (1 - (143134737 / 8143134737 : ℝ)) =
    (4143134737 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt64 : Nat.primeCounting 311 = 64 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper66 : (4189654753 / 1000000000 : ℝ) ≥ Real.log (66 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (2 / 130 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 130 : ℝ)) / (1 - (2 / 130 : ℝ)) =
    (66 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper66 : (1432618343 / 1000000000 : ℝ) ≥ Real.log (4189654753 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (189654753 / 8189654753 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (189654753 / 8189654753 : ℝ)) / (1 - (189654753 / 8189654753 : ℝ)) =
    (4189654753 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt67 : Nat.primeCounting 331 = 67 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper69 : (4234106515 / 1000000000 : ℝ) ≥ Real.log (69 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (5 / 133 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 133 : ℝ)) / (1 - (5 / 133 : ℝ)) =
    (69 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper69 : (1443172340 / 1000000000 : ℝ) ≥ Real.log (4234106515 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (234106515 / 8234106515 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (234106515 / 8234106515 : ℝ)) / (1 - (234106515 / 8234106515 : ℝ)) =
    (4234106515 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt70 : Nat.primeCounting 349 = 70 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper72 : (4276666130 / 1000000000 : ℝ) ≥ Real.log (72 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (8 / 136 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 136 : ℝ)) / (1 - (8 / 136 : ℝ)) =
    (72 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper72 : (1453173775 / 1000000000 : ℝ) ≥ Real.log (4276666130 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (276666130 / 8276666130 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (276666130 / 8276666130 : ℝ)) / (1 - (276666130 / 8276666130 : ℝ)) =
    (4276666130 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt73 : Nat.primeCounting 367 = 73 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper75 : (4317488124 / 1000000000 : ℝ) ≥ Real.log (75 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (11 / 139 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 139 : ℝ)) / (1 - (11 / 139 : ℝ)) =
    (75 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper75 : (1462673791 / 1000000000 : ℝ) ≥ Real.log (4317488124 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (317488124 / 8317488124 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (317488124 / 8317488124 : ℝ)) / (1 - (317488124 / 8317488124 : ℝ)) =
    (4317488124 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt76 : Nat.primeCounting 383 = 76 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper78 : (4356708837 / 1000000000 : ℝ) ≥ Real.log (78 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (14 / 142 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (14 / 142 : ℝ)) / (1 - (14 / 142 : ℝ)) =
    (78 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper78 : (1471716929 / 1000000000 : ℝ) ≥ Real.log (4356708837 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (356708837 / 8356708837 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (356708837 / 8356708837 : ℝ)) / (1 - (356708837 / 8356708837 : ℝ)) =
    (4356708837 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt79 : Nat.primeCounting 401 = 79 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper81 : (4394449165 / 1000000000 : ℝ) ≥ Real.log (81 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (17 / 145 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (17 / 145 : ℝ)) / (1 - (17 / 145 : ℝ)) =
    (81 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper81 : (1480342202 / 1000000000 : ℝ) ≥ Real.log (4394449165 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (394449165 / 8394449165 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (394449165 / 8394449165 : ℝ)) / (1 - (394449165 / 8394449165 : ℝ)) =
    (4394449165 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt82 : Nat.primeCounting 421 = 82 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper84 : (4430816809 / 1000000000 : ℝ) ≥ Real.log (84 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (20 / 148 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (20 / 148 : ℝ)) / (1 - (20 / 148 : ℝ)) =
    (84 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper84 : (1488583959 / 1000000000 : ℝ) ≥ Real.log (4430816809 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (430816809 / 8430816809 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (430816809 / 8430816809 : ℝ)) / (1 - (430816809 / 8430816809 : ℝ)) =
    (4430816809 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt85 : Nat.primeCounting 439 = 85 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper87 : (4465908129 / 1000000000 : ℝ) ≥ Real.log (87 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (23 / 151 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (23 / 151 : ℝ)) / (1 - (23 / 151 : ℝ)) =
    (87 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper87 : (1496472593 / 1000000000 : ℝ) ≥ Real.log (4465908129 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (465908129 / 8465908129 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (465908129 / 8465908129 : ℝ)) / (1 - (465908129 / 8465908129 : ℝ)) =
    (4465908129 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt88 : Nat.primeCounting 457 = 88 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper90 : (4499809681 / 1000000000 : ℝ) ≥ Real.log (90 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (26 / 154 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (26 / 154 : ℝ)) / (1 - (26 / 154 : ℝ)) =
    (90 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper90 : (1504035113 / 1000000000 : ℝ) ≥ Real.log (4499809681 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (499809681 / 8499809681 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (499809681 / 8499809681 : ℝ)) / (1 - (499809681 / 8499809681 : ℝ)) =
    (4499809681 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt91 : Nat.primeCounting 467 = 91 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper92 : (4521788588 / 1000000000 : ℝ) ≥ Real.log (92 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (28 / 156 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (28 / 156 : ℝ)) / (1 - (28 / 156 : ℝ)) =
    (92 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper92 : (1508907631 / 1000000000 : ℝ) ≥ Real.log (4521788588 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (521788588 / 8521788588 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (521788588 / 8521788588 : ℝ)) / (1 - (521788588 / 8521788588 : ℝ)) =
    (4521788588 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt93 : Nat.primeCounting 487 = 93 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper95 : (4553876902 / 1000000000 : ℝ) ≥ Real.log (95 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (31 / 159 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (31 / 159 : ℝ)) / (1 - (31 / 159 : ℝ)) =
    (95 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper95 : (1515978947 / 1000000000 : ℝ) ≥ Real.log (4553876902 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (553876902 / 8553876902 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (553876902 / 8553876902 : ℝ)) / (1 - (553876902 / 8553876902 : ℝ)) =
    (4553876902 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt96 : Nat.primeCounting 503 = 96 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper97 : (4574710989 / 1000000000 : ℝ) ≥ Real.log (97 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (33 / 161 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (33 / 161 : ℝ)) / (1 - (33 / 161 : ℝ)) =
    (97 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper97 : (1520543535 / 1000000000 : ℝ) ≥ Real.log (4574710989 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (574710989 / 8574710989 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (574710989 / 8574710989 : ℝ)) / (1 - (574710989 / 8574710989 : ℝ)) =
    (4574710989 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

set_option maxRecDepth 4096 in
private theorem countAt98 : Nat.primeCounting 521 = 98 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper100 : (4605170196 / 1000000000 : ℝ) ≥ Real.log (100 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (36 / 164 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (36 / 164 : ℝ)) / (1 - (36 / 164 : ℝ)) =
    (100 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper100 : (1527179638 / 1000000000 : ℝ) ≥ Real.log (4605170196 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (605170196 / 8605170196 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (605170196 / 8605170196 : ℝ)) / (1 - (605170196 / 8605170196 : ℝ)) =
    (4605170196 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

theorem target_bound : target_pred (4148285/1000000) := by
  intro p hp
  dsimp only
  rw [countIcc]
  generalize hc : Nat.primeCounting p = n
  intro ⟨hlo, hhi⟩
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hlo
  have hn0 : 0 < (n : ℝ) := by linarith
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  by_cases hm : n ≤ 2
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt2
      logUpper2 loglogUpper2 hln (by norm_num [max_def])
  by_cases hm : n ≤ 3
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt3
      logUpper3 loglogUpper3 hln (by norm_num [max_def])
  by_cases hm : n ≤ 4
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt4
      logUpper4 loglogUpper4 hln (by norm_num [max_def])
  by_cases hm : n ≤ 5
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt5
      logUpper5 loglogUpper5 hln (by norm_num [max_def])
  by_cases hm : n ≤ 6
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt6
      logUpper6 loglogUpper6 hln (by norm_num [max_def])
  by_cases hm : n ≤ 7
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt7
      logUpper7 loglogUpper7 hln (by norm_num [max_def])
  by_cases hm : n ≤ 8
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt8
      logUpper8 loglogUpper8 hln (by norm_num [max_def])
  by_cases hm : n ≤ 9
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt9
      logUpper9 loglogUpper9 hln (by norm_num [max_def])
  by_cases hm : n ≤ 10
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt10
      logUpper10 loglogUpper10 hln (by norm_num [max_def])
  by_cases hm : n ≤ 11
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt11
      logUpper11 loglogUpper11 hln (by norm_num [max_def])
  by_cases hm : n ≤ 13
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt12
      logUpper13 loglogUpper13 hln (by norm_num [max_def])
  by_cases hm : n ≤ 14
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt14
      logUpper14 loglogUpper14 hln (by norm_num [max_def])
  by_cases hm : n ≤ 15
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt15
      logUpper15 loglogUpper15 hln (by norm_num [max_def])
  by_cases hm : n ≤ 16
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt16
      logUpper16 loglogUpper16 hln (by norm_num [max_def])
  by_cases hm : n ≤ 18
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt17
      logUpper18 loglogUpper18 hln (by norm_num [max_def])
  by_cases hm : n ≤ 20
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt19
      logUpper20 loglogUpper20 hln (by norm_num [max_def])
  by_cases hm : n ≤ 21
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt21
      logUpper21 loglogUpper21 hln (by norm_num [max_def])
  by_cases hm : n ≤ 22
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt22
      logUpper22 loglogUpper22 hln (by norm_num [max_def])
  by_cases hm : n ≤ 23
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt23
      logUpper23 loglogUpper23 hln (by norm_num [max_def])
  by_cases hm : n ≤ 25
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt24
      logUpper25 loglogUpper25 hln (by norm_num [max_def])
  by_cases hm : n ≤ 27
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt26
      logUpper27 loglogUpper27 hln (by norm_num [max_def])
  by_cases hm : n ≤ 28
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt28
      logUpper28 loglogUpper28 hln (by norm_num [max_def])
  by_cases hm : n ≤ 29
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt29
      logUpper29 loglogUpper29 hln (by norm_num [max_def])
  by_cases hm : n ≤ 30
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt30
      logUpper30 loglogUpper30 hln (by norm_num [max_def])
  by_cases hm : n ≤ 32
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt31
      logUpper32 loglogUpper32 hln (by norm_num [max_def])
  by_cases hm : n ≤ 34
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt33
      logUpper34 loglogUpper34 hln (by norm_num [max_def])
  by_cases hm : n ≤ 37
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt35
      logUpper37 loglogUpper37 hln (by norm_num [max_def])
  by_cases hm : n ≤ 39
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt38
      logUpper39 loglogUpper39 hln (by norm_num [max_def])
  by_cases hm : n ≤ 41
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt40
      logUpper41 loglogUpper41 hln (by norm_num [max_def])
  by_cases hm : n ≤ 43
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt42
      logUpper43 loglogUpper43 hln (by norm_num [max_def])
  by_cases hm : n ≤ 45
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt44
      logUpper45 loglogUpper45 hln (by norm_num [max_def])
  by_cases hm : n ≤ 46
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt46
      logUpper46 loglogUpper46 hln (by norm_num [max_def])
  by_cases hm : n ≤ 48
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt47
      logUpper48 loglogUpper48 hln (by norm_num [max_def])
  by_cases hm : n ≤ 51
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt49
      logUpper51 loglogUpper51 hln (by norm_num [max_def])
  by_cases hm : n ≤ 53
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt52
      logUpper53 loglogUpper53 hln (by norm_num [max_def])
  by_cases hm : n ≤ 55
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt54
      logUpper55 loglogUpper55 hln (by norm_num [max_def])
  by_cases hm : n ≤ 58
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt56
      logUpper58 loglogUpper58 hln (by norm_num [max_def])
  by_cases hm : n ≤ 60
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt59
      logUpper60 loglogUpper60 hln (by norm_num [max_def])
  by_cases hm : n ≤ 61
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt61
      logUpper61 loglogUpper61 hln (by norm_num [max_def])
  by_cases hm : n ≤ 63
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt62
      logUpper63 loglogUpper63 hln (by norm_num [max_def])
  by_cases hm : n ≤ 66
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt64
      logUpper66 loglogUpper66 hln (by norm_num [max_def])
  by_cases hm : n ≤ 69
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt67
      logUpper69 loglogUpper69 hln (by norm_num [max_def])
  by_cases hm : n ≤ 72
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt70
      logUpper72 loglogUpper72 hln (by norm_num [max_def])
  by_cases hm : n ≤ 75
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt73
      logUpper75 loglogUpper75 hln (by norm_num [max_def])
  by_cases hm : n ≤ 78
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt76
      logUpper78 loglogUpper78 hln (by norm_num [max_def])
  by_cases hm : n ≤ 81
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt79
      logUpper81 loglogUpper81 hln (by norm_num [max_def])
  by_cases hm : n ≤ 84
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt82
      logUpper84 loglogUpper84 hln (by norm_num [max_def])
  by_cases hm : n ≤ 87
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt85
      logUpper87 loglogUpper87 hln (by norm_num [max_def])
  by_cases hm : n ≤ 90
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt88
      logUpper90 loglogUpper90 hln (by norm_num [max_def])
  by_cases hm : n ≤ 92
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt91
      logUpper92 loglogUpper92 hln (by norm_num [max_def])
  by_cases hm : n ≤ 95
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt93
      logUpper95 loglogUpper95 hln (by norm_num [max_def])
  by_cases hm : n ≤ 97
  · exact fromBlock (by omega) hm hn0 (by norm_num) hc countAt96
      logUpper97 loglogUpper97 hln (by norm_num [max_def])
  exact fromBlock (by omega) hhi hn0 (by norm_num) hc countAt98
      logUpper100 loglogUpper100 hln (by norm_num [max_def])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
