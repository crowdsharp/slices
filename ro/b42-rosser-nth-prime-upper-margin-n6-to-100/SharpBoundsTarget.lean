import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.Nodup
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Basic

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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b42-rosser-nth-prime-upper-margin-n6-to-100/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Minimum Rosser–Schoenfeld Upper Safety Margin min_{6 ≤ n ≤ 100} (n(ln n + ln ln n) − p_n) ≥ C (`min_{6 <= n <= 100} (n * (ln(n) + ln(ln(n))) - p_n) >= C  (1 -> sharp 1.2497453... at n = 6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ (Finset.Icc 2 550).filter Nat.Prime, (let n := ((Finset.Icc 2 p).filter Nat.Prime).card; 6 ≤ n ∧ n ≤ 100 → C ≤ (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) - (p : ℝ))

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

private theorem fromBlock {a m n p q : ℕ} {l₁ l₂ : ℝ}
    (ha : a ≤ n) (hm : n ≤ m) (ha0 : 0 < (a : ℝ)) (hp : p.Prime)
    (hcount : Nat.primeCounting p = n) (hq : Nat.primeCounting q = m)
    (hl₁ : l₁ ≤ Real.log a) (hl₂ : l₂ ≤ Real.log l₁)
    (hl₁0 : 0 < l₁) (hl₂0 : 0 ≤ l₂)
    (hbound : (1249745/1000000 : ℝ) + q ≤ (a : ℝ) * (l₁ + l₂)) : (1249745/1000000 : ℝ) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n)) - p := by
  have hpa : (p : ℝ) ≤ q := by exact_mod_cast primeLeOfCount (q := q) hp (by omega)
  have han : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hlog : l₁ ≤ Real.log n := hl₁.trans (Real.log_le_log ha0 han)
  have hloglog : l₂ ≤ Real.log (Real.log n) := hl₂.trans (Real.log_le_log hl₁0 hlog)
  have hs : l₁ + l₂ ≤ Real.log n + Real.log (Real.log n) := by
    exact add_le_add hlog hloglog
  have hs0 : 0 ≤ l₁ + l₂ := by positivity
  have hfinal := hbound.trans (mul_le_mul han hs hs0 (by positivity))
  linarith only [hpa, hfinal]

private theorem logLower6 : (1791759459 / 1000000000 : ℝ) ≤ Real.log (6 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (2 / 10 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 10 : ℝ)) / (1 - (2 / 10 : ℝ)) =
    (6 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower6 : (583198067 / 1000000000 : ℝ) ≤ Real.log (1791759459 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (791759459 / 2791759459 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (791759459 / 2791759459 : ℝ)) / (1 - (791759459 / 2791759459 : ℝ)) =
    (1791759459 / 1000000000 : ℝ) / 2 ^ 0 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt13 : Nat.primeCounting 13 = 6 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower7 : (1945910139 / 1000000000 : ℝ) ≤ Real.log (7 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (3 / 11 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 11 : ℝ)) / (1 - (3 / 11 : ℝ)) =
    (7 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower7 : (665729797 / 1000000000 : ℝ) ≤ Real.log (1945910139 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (945910139 / 2945910139 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (945910139 / 2945910139 : ℝ)) / (1 - (945910139 / 2945910139 : ℝ)) =
    (1945910139 / 1000000000 : ℝ) / 2 ^ 0 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt17 : Nat.primeCounting 17 = 7 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower8 : (2079441531 / 1000000000 : ℝ) ≤ Real.log (8 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (0 / 16 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 16 : ℝ)) / (1 - (0 / 16 : ℝ)) =
    (8 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower8 : (732099354 / 1000000000 : ℝ) ≤ Real.log (2079441531 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (79441531 / 4079441531 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (79441531 / 4079441531 : ℝ)) / (1 - (79441531 / 4079441531 : ℝ)) =
    (2079441531 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt19 : Nat.primeCounting 19 = 8 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower9 : (2197224567 / 1000000000 : ℝ) ≤ Real.log (9 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 17 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1 / 17 : ℝ)) / (1 - (1 / 17 : ℝ)) =
    (9 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower9 : (787194995 / 1000000000 : ℝ) ≤ Real.log (2197224567 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (197224567 / 4197224567 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (197224567 / 4197224567 : ℝ)) / (1 - (197224567 / 4197224567 : ℝ)) =
    (2197224567 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt23 : Nat.primeCounting 23 = 9 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower10 : (2302585082 / 1000000000 : ℝ) ≤ Real.log (10 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (2 / 18 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 18 : ℝ)) / (1 - (2 / 18 : ℝ)) =
    (10 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower10 : (834032432 / 1000000000 : ℝ) ≤ Real.log (2302585082 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (302585082 / 4302585082 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (302585082 / 4302585082 : ℝ)) / (1 - (302585082 / 4302585082 : ℝ)) =
    (2302585082 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt29 : Nat.primeCounting 29 = 10 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower11 : (2397895262 / 1000000000 : ℝ) ≤ Real.log (11 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (3 / 19 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 19 : ℝ)) / (1 - (3 / 19 : ℝ)) =
    (11 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower11 : (874591370 / 1000000000 : ℝ) ≤ Real.log (2397895262 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (397895262 / 4397895262 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (397895262 / 4397895262 : ℝ)) / (1 - (397895262 / 4397895262 : ℝ)) =
    (2397895262 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt31 : Nat.primeCounting 31 = 11 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower12 : (2484906639 / 1000000000 : ℝ) ≤ Real.log (12 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (4 / 20 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (4 / 20 : ℝ)) / (1 - (4 / 20 : ℝ)) =
    (12 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower12 : (910235081 / 1000000000 : ℝ) ≤ Real.log (2484906639 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (484906639 / 4484906639 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (484906639 / 4484906639 : ℝ)) / (1 - (484906639 / 4484906639 : ℝ)) =
    (2484906639 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt37 : Nat.primeCounting 37 = 12 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower13 : (2564949347 / 1000000000 : ℝ) ≤ Real.log (13 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (5 / 21 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 21 : ℝ)) / (1 - (5 / 21 : ℝ)) =
    (13 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower13 : (941938722 / 1000000000 : ℝ) ≤ Real.log (2564949347 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (564949347 / 4564949347 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (564949347 / 4564949347 : ℝ)) / (1 - (564949347 / 4564949347 : ℝ)) =
    (2564949347 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt43 : Nat.primeCounting 43 = 14 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower15 : (2708050191 / 1000000000 : ℝ) ≤ Real.log (15 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (7 / 23 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7 / 23 : ℝ)) / (1 - (7 / 23 : ℝ)) =
    (15 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower15 : (996228881 / 1000000000 : ℝ) ≤ Real.log (2708050191 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (708050191 / 4708050191 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (708050191 / 4708050191 : ℝ)) / (1 - (708050191 / 4708050191 : ℝ)) =
    (2708050191 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt53 : Nat.primeCounting 53 = 16 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower17 : (2833213334 / 1000000000 : ℝ) ≤ Real.log (17 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 33 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1 / 33 : ℝ)) / (1 - (1 / 33 : ℝ)) =
    (17 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower17 : (1041411513 / 1000000000 : ℝ) ≤ Real.log (2833213334 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (833213334 / 4833213334 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (833213334 / 4833213334 : ℝ)) / (1 - (833213334 / 4833213334 : ℝ)) =
    (2833213334 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt61 : Nat.primeCounting 61 = 18 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower19 : (2944438969 / 1000000000 : ℝ) ≤ Real.log (19 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (3 / 35 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 35 : ℝ)) / (1 - (3 / 35 : ℝ)) =
    (19 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower19 : (1079918288 / 1000000000 : ℝ) ≤ Real.log (2944438969 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (944438969 / 4944438969 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (944438969 / 4944438969 : ℝ)) / (1 - (944438969 / 4944438969 : ℝ)) =
    (2944438969 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt73 : Nat.primeCounting 73 = 21 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower22 : (3091042443 / 1000000000 : ℝ) ≤ Real.log (22 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (6 / 38 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (6 / 38 : ℝ)) / (1 - (6 / 38 : ℝ)) =
    (22 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower22 : (1128508386 / 1000000000 : ℝ) ≤ Real.log (3091042443 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1091042443 / 5091042443 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1091042443 / 5091042443 : ℝ)) / (1 - (1091042443 / 5091042443 : ℝ)) =
    (3091042443 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt89 : Nat.primeCounting 89 = 24 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower25 : (3218875814 / 1000000000 : ℝ) ≤ Real.log (25 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (9 / 41 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (9 / 41 : ℝ)) / (1 - (9 / 41 : ℝ)) =
    (25 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower25 : (1169032164 / 1000000000 : ℝ) ≤ Real.log (3218875814 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1218875814 / 5218875814 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1218875814 / 5218875814 : ℝ)) / (1 - (1218875814 / 5218875814 : ℝ)) =
    (3218875814 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt107 : Nat.primeCounting 107 = 28 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower29 : (3367295819 / 1000000000 : ℝ) ≤ Real.log (29 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (13 / 45 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (13 / 45 : ℝ)) / (1 - (13 / 45 : ℝ)) =
    (29 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower29 : (1214109986 / 1000000000 : ℝ) ≤ Real.log (3367295819 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1367295819 / 5367295819 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1367295819 / 5367295819 : ℝ)) / (1 - (1367295819 / 5367295819 : ℝ)) =
    (3367295819 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt131 : Nat.primeCounting 131 = 32 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower33 : (3496507551 / 1000000000 : ℝ) ≤ Real.log (33 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 65 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1 / 65 : ℝ)) / (1 - (1 / 65 : ℝ)) =
    (33 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower33 : (1251764619 / 1000000000 : ℝ) ≤ Real.log (3496507551 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1496507551 / 5496507551 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1496507551 / 5496507551 : ℝ)) / (1 - (1496507551 / 5496507551 : ℝ)) =
    (3496507551 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt151 : Nat.primeCounting 151 = 36 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower37 : (3610917902 / 1000000000 : ℝ) ≤ Real.log (37 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (5 / 69 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 69 : ℝ)) / (1 - (5 / 69 : ℝ)) =
    (37 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower37 : (1283961998 / 1000000000 : ℝ) ≤ Real.log (3610917902 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1610917902 / 5610917902 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1610917902 / 5610917902 : ℝ)) / (1 - (1610917902 / 5610917902 : ℝ)) =
    (3610917902 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt179 : Nat.primeCounting 179 = 41 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower42 : (3737669608 / 1000000000 : ℝ) ≤ Real.log (42 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (10 / 74 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (10 / 74 : ℝ)) / (1 - (10 / 74 : ℝ)) =
    (42 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower42 : (1318462309 / 1000000000 : ℝ) ≤ Real.log (3737669608 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1737669608 / 5737669608 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1737669608 / 5737669608 : ℝ)) / (1 - (1737669608 / 5737669608 : ℝ)) =
    (3737669608 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt211 : Nat.primeCounting 211 = 47 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower48 : (3871201000 / 1000000000 : ℝ) ≤ Real.log (48 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (16 / 80 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (16 / 80 : ℝ)) / (1 - (16 / 80 : ℝ)) =
    (48 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower48 : (1353564786 / 1000000000 : ℝ) ≤ Real.log (3871201000 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1871201000 / 5871201000 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1871201000 / 5871201000 : ℝ)) / (1 - (1871201000 / 5871201000 : ℝ)) =
    (3871201000 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt241 : Nat.primeCounting 241 = 53 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower54 : (3988984036 / 1000000000 : ℝ) ≤ Real.log (54 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (22 / 86 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (22 / 86 : ℝ)) / (1 - (22 / 86 : ℝ)) =
    (54 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower54 : (1383536562 / 1000000000 : ℝ) ≤ Real.log (3988984036 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1988984036 / 5988984036 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1988984036 / 5988984036 : ℝ)) / (1 - (1988984036 / 5988984036 : ℝ)) =
    (3988984036 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt283 : Nat.primeCounting 283 = 61 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower62 : (4127134375 / 1000000000 : ℝ) ≤ Real.log (62 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (30 / 94 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (30 / 94 : ℝ)) / (1 - (30 / 94 : ℝ)) =
    (62 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower62 : (1417583302 / 1000000000 : ℝ) ≤ Real.log (4127134375 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (127134375 / 8127134375 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (127134375 / 8127134375 : ℝ)) / (1 - (127134375 / 8127134375 : ℝ)) =
    (4127134375 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt337 : Nat.primeCounting 337 = 68 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower69 : (4234106494 / 1000000000 : ℝ) ≤ Real.log (69 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (5 / 133 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 133 : ℝ)) / (1 - (5 / 133 : ℝ)) =
    (69 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower69 : (1443172316 / 1000000000 : ℝ) ≤ Real.log (4234106494 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (234106494 / 8234106494 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (234106494 / 8234106494 : ℝ)) / (1 - (234106494 / 8234106494 : ℝ)) =
    (4234106494 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt389 : Nat.primeCounting 389 = 77 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower78 : (4356708816 / 1000000000 : ℝ) ≤ Real.log (78 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (14 / 142 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (14 / 142 : ℝ)) / (1 - (14 / 142 : ℝ)) =
    (78 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower78 : (1471716905 / 1000000000 : ℝ) ≤ Real.log (4356708816 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (356708816 / 8356708816 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (356708816 / 8356708816 : ℝ)) / (1 - (356708816 / 8356708816 : ℝ)) =
    (4356708816 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt449 : Nat.primeCounting 449 = 87 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower88 : (4477336804 / 1000000000 : ℝ) ≤ Real.log (88 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (24 / 152 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (24 / 152 : ℝ)) / (1 - (24 / 152 : ℝ)) =
    (88 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower88 : (1499028398 / 1000000000 : ℝ) ≤ Real.log (4477336804 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (477336804 / 8477336804 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (477336804 / 8477336804 : ℝ)) / (1 - (477336804 / 8477336804 : ℝ)) =
    (4477336804 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt523 : Nat.primeCounting 523 = 99 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower100 : (4605170175 / 1000000000 : ℝ) ≤ Real.log (100 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (36 / 164 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (36 / 164 : ℝ)) / (1 - (36 / 164 : ℝ)) =
    (100 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower100 : (1527179615 / 1000000000 : ℝ) ≤ Real.log (4605170175 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (605170175 / 8605170175 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (605170175 / 8605170175 : ℝ)) / (1 - (605170175 / 8605170175 : ℝ)) =
    (4605170175 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt541 : Nat.primeCounting 541 = 100 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

theorem target_bound : target_pred (1249745/1000000) := by
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  dsimp only
  rw [countIcc]
  generalize hcount : Nat.primeCounting p = n
  intro ⟨hlo, hhi⟩
  by_cases hend : n ≤ 6
  · exact fromBlock (a := 6) (by omega) hend (by norm_num)
      hprime hcount countAt13 logLower6 loglogLower6 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 7
  · exact fromBlock (a := 7) (by omega) hend (by norm_num)
      hprime hcount countAt17 logLower7 loglogLower7 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 8
  · exact fromBlock (a := 8) (by omega) hend (by norm_num)
      hprime hcount countAt19 logLower8 loglogLower8 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 9
  · exact fromBlock (a := 9) (by omega) hend (by norm_num)
      hprime hcount countAt23 logLower9 loglogLower9 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 10
  · exact fromBlock (a := 10) (by omega) hend (by norm_num)
      hprime hcount countAt29 logLower10 loglogLower10 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 11
  · exact fromBlock (a := 11) (by omega) hend (by norm_num)
      hprime hcount countAt31 logLower11 loglogLower11 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 12
  · exact fromBlock (a := 12) (by omega) hend (by norm_num)
      hprime hcount countAt37 logLower12 loglogLower12 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 14
  · exact fromBlock (a := 13) (by omega) hend (by norm_num)
      hprime hcount countAt43 logLower13 loglogLower13 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 16
  · exact fromBlock (a := 15) (by omega) hend (by norm_num)
      hprime hcount countAt53 logLower15 loglogLower15 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 18
  · exact fromBlock (a := 17) (by omega) hend (by norm_num)
      hprime hcount countAt61 logLower17 loglogLower17 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 21
  · exact fromBlock (a := 19) (by omega) hend (by norm_num)
      hprime hcount countAt73 logLower19 loglogLower19 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 24
  · exact fromBlock (a := 22) (by omega) hend (by norm_num)
      hprime hcount countAt89 logLower22 loglogLower22 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 28
  · exact fromBlock (a := 25) (by omega) hend (by norm_num)
      hprime hcount countAt107 logLower25 loglogLower25 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 32
  · exact fromBlock (a := 29) (by omega) hend (by norm_num)
      hprime hcount countAt131 logLower29 loglogLower29 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 36
  · exact fromBlock (a := 33) (by omega) hend (by norm_num)
      hprime hcount countAt151 logLower33 loglogLower33 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 41
  · exact fromBlock (a := 37) (by omega) hend (by norm_num)
      hprime hcount countAt179 logLower37 loglogLower37 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 47
  · exact fromBlock (a := 42) (by omega) hend (by norm_num)
      hprime hcount countAt211 logLower42 loglogLower42 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 53
  · exact fromBlock (a := 48) (by omega) hend (by norm_num)
      hprime hcount countAt241 logLower48 loglogLower48 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 61
  · exact fromBlock (a := 54) (by omega) hend (by norm_num)
      hprime hcount countAt283 logLower54 loglogLower54 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 68
  · exact fromBlock (a := 62) (by omega) hend (by norm_num)
      hprime hcount countAt337 logLower62 loglogLower62 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 77
  · exact fromBlock (a := 69) (by omega) hend (by norm_num)
      hprime hcount countAt389 logLower69 loglogLower69 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 87
  · exact fromBlock (a := 78) (by omega) hend (by norm_num)
      hprime hcount countAt449 logLower78 loglogLower78 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 99
  · exact fromBlock (a := 88) (by omega) hend (by norm_num)
      hprime hcount countAt523 logLower88 loglogLower88 (by norm_num) (by norm_num) (by norm_num)
  exact fromBlock (a := 100) (by omega) hhi (by norm_num)
      hprime hcount countAt541 logLower100 loglogLower100 (by norm_num) (by norm_num) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
