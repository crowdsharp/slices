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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under du/b39-dusart-pn-second-term-coeff-n6-to-200/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Dusart Second-Term Coefficient max_{6≤n≤200} (p_n − n log n) / (n log log n) ≤ C (`max_{6 <= n <= 200} (p_n - n * log n) / (n * log(log n)) <= C  (0.725011... at n = 7, p_7 = 17 < 1.0)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n p : ℕ, 6 ≤ n ∧ n ≤ 200 ∧ p ≤ 1300 ∧ Nat.Prime p ∧ (((Finset.Icc 2 p).filter Nat.Prime).card) = n → ((p : ℝ) - (n : ℝ) * Real.log (n : ℝ)) ≤ C * ((n : ℝ) * Real.log (Real.log (n : ℝ)))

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
    (hbound : (q : ℝ) ≤ (a : ℝ) * (l₁ + (725011/1000000 : ℝ) * l₂)) : (p : ℝ) - (n : ℝ) * Real.log n ≤ (725011/1000000 : ℝ) * ((n : ℝ) * Real.log (Real.log n)) := by
  have hpa : (p : ℝ) ≤ q := by exact_mod_cast primeLeOfCount (q := q) hp (by omega)
  have han : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hlog : l₁ ≤ Real.log n := hl₁.trans (Real.log_le_log ha0 han)
  have hloglog : l₂ ≤ Real.log (Real.log n) := hl₂.trans (Real.log_le_log hl₁0 hlog)
  have hs : l₁ + (725011/1000000 : ℝ) * l₂ ≤ Real.log n + (725011/1000000 : ℝ) * Real.log (Real.log n) := by
    exact add_le_add hlog (mul_le_mul_of_nonneg_left hloglog (by norm_num))
  have hs0 : 0 ≤ l₁ + (725011/1000000 : ℝ) * l₂ := by positivity
  have hfinal := hbound.trans (mul_le_mul han hs hs0 (by positivity))
  nlinarith only [hpa, hfinal]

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
private theorem countAt41 : Nat.primeCounting 41 = 13 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower14 : (2639057319 / 1000000000 : ℝ) ≤ Real.log (14 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (6 / 22 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (6 / 22 : ℝ)) / (1 - (6 / 22 : ℝ)) =
    (14 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower14 : (970421769 / 1000000000 : ℝ) ≤ Real.log (2639057319 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (639057319 / 4639057319 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (639057319 / 4639057319 : ℝ)) / (1 - (639057319 / 4639057319 : ℝ)) =
    (2639057319 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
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
private theorem countAt47 : Nat.primeCounting 47 = 15 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower16 : (2772588712 / 1000000000 : ℝ) ≤ Real.log (16 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (0 / 32 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 32 : ℝ)) / (1 - (0 / 32 : ℝ)) =
    (16 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower16 : (1019781428 / 1000000000 : ℝ) ≤ Real.log (2772588712 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (772588712 / 4772588712 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (772588712 / 4772588712 : ℝ)) / (1 - (772588712 / 4772588712 : ℝ)) =
    (2772588712 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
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
private theorem countAt67 : Nat.primeCounting 67 = 19 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower20 : (2995732263 / 1000000000 : ℝ) ≤ Real.log (20 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (4 / 36 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (4 / 36 : ℝ)) / (1 - (4 / 36 : ℝ)) =
    (20 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower20 : (1097188688 / 1000000000 : ℝ) ≤ Real.log (2995732263 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (995732263 / 4995732263 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (995732263 / 4995732263 : ℝ)) / (1 - (995732263 / 4995732263 : ℝ)) =
    (2995732263 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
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
private theorem countAt83 : Nat.primeCounting 83 = 23 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower24 : (3178053820 / 1000000000 : ℝ) ≤ Real.log (24 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (8 / 40 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 40 : ℝ)) / (1 - (8 / 40 : ℝ)) =
    (24 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower24 : (1156268995 / 1000000000 : ℝ) ≤ Real.log (3178053820 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1178053820 / 5178053820 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1178053820 / 5178053820 : ℝ)) / (1 - (1178053820 / 5178053820 : ℝ)) =
    (3178053820 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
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
private theorem countAt101 : Nat.primeCounting 101 = 26 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower27 : (3295836856 / 1000000000 : ℝ) ≤ Real.log (27 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (11 / 43 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 43 : ℝ)) / (1 - (11 / 43 : ℝ)) =
    (27 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower27 : (1192660105 / 1000000000 : ℝ) ≤ Real.log (3295836856 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1295836856 / 5295836856 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1295836856 / 5295836856 : ℝ)) / (1 - (1295836856 / 5295836856 : ℝ)) =
    (3295836856 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt109 : Nat.primeCounting 109 = 29 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower30 : (3401197371 / 1000000000 : ℝ) ≤ Real.log (30 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (14 / 46 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (14 / 46 : ℝ)) / (1 - (14 / 46 : ℝ)) =
    (30 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower30 : (1224127529 / 1000000000 : ℝ) ≤ Real.log (3401197371 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1401197371 / 5401197371 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1401197371 / 5401197371 : ℝ)) / (1 - (1401197371 / 5401197371 : ℝ)) =
    (3401197371 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt127 : Nat.primeCounting 127 = 31 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower32 : (3465735892 / 1000000000 : ℝ) ≤ Real.log (32 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (0 / 64 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 64 : ℝ)) / (1 - (0 / 64 : ℝ)) =
    (32 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower32 : (1242924980 / 1000000000 : ℝ) ≤ Real.log (3465735892 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1465735892 / 5465735892 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1465735892 / 5465735892 : ℝ)) / (1 - (1465735892 / 5465735892 : ℝ)) =
    (3465735892 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt139 : Nat.primeCounting 139 = 34 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower35 : (3555348051 / 1000000000 : ℝ) ≤ Real.log (35 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (3 / 67 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 67 : ℝ)) / (1 - (3 / 67 : ℝ)) =
    (35 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower35 : (1268452955 / 1000000000 : ℝ) ≤ Real.log (3555348051 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1555348051 / 5555348051 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1555348051 / 5555348051 : ℝ)) / (1 - (1555348051 / 5555348051 : ℝ)) =
    (3555348051 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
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
private theorem countAt167 : Nat.primeCounting 167 = 39 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower40 : (3688879444 / 1000000000 : ℝ) ≤ Real.log (40 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (8 / 72 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 72 : ℝ)) / (1 - (8 / 72 : ℝ)) =
    (40 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower40 : (1305322730 / 1000000000 : ℝ) ≤ Real.log (3688879444 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1688879444 / 5688879444 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1688879444 / 5688879444 : ℝ)) / (1 - (1688879444 / 5688879444 : ℝ)) =
    (3688879444 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt181 : Nat.primeCounting 181 = 42 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower43 : (3761200105 / 1000000000 : ℝ) ≤ Real.log (43 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (11 / 75 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 75 : ℝ)) / (1 - (11 / 75 : ℝ)) =
    (43 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower43 : (1324738075 / 1000000000 : ℝ) ≤ Real.log (3761200105 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1761200105 / 5761200105 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1761200105 / 5761200105 : ℝ)) / (1 - (1761200105 / 5761200105 : ℝ)) =
    (3761200105 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt199 : Nat.primeCounting 199 = 46 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower47 : (3850147591 / 1000000000 : ℝ) ≤ Real.log (47 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (15 / 79 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (15 / 79 : ℝ)) / (1 - (15 / 79 : ℝ)) =
    (47 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower47 : (1348111474 / 1000000000 : ℝ) ≤ Real.log (3850147591 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1850147591 / 5850147591 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1850147591 / 5850147591 : ℝ)) / (1 - (1850147591 / 5850147591 : ℝ)) =
    (3850147591 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt223 : Nat.primeCounting 223 = 48 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower49 : (3891820288 / 1000000000 : ℝ) ≤ Real.log (49 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (17 / 81 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (17 / 81 : ℝ)) / (1 - (17 / 81 : ℝ)) =
    (49 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower49 : (1358876980 / 1000000000 : ℝ) ≤ Real.log (3891820288 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1891820288 / 5891820288 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1891820288 / 5891820288 : ℝ)) / (1 - (1891820288 / 5891820288 : ℝ)) =
    (3891820288 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt233 : Nat.primeCounting 233 = 51 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower52 : (3951243708 / 1000000000 : ℝ) ≤ Real.log (52 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (20 / 84 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (20 / 84 : ℝ)) / (1 - (20 / 84 : ℝ)) =
    (52 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower52 : (1374030384 / 1000000000 : ℝ) ≤ Real.log (3951243708 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1951243708 / 5951243708 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1951243708 / 5951243708 : ℝ)) / (1 - (1951243708 / 5951243708 : ℝ)) =
    (3951243708 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt257 : Nat.primeCounting 257 = 55 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower56 : (4025351680 / 1000000000 : ℝ) ≤ Real.log (56 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (24 / 88 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (24 / 88 : ℝ)) / (1 - (24 / 88 : ℝ)) =
    (56 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower56 : (1392612272 / 1000000000 : ℝ) ≤ Real.log (4025351680 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (25351680 / 8025351680 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (25351680 / 8025351680 : ℝ)) / (1 - (25351680 / 8025351680 : ℝ)) =
    (4025351680 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt281 : Nat.primeCounting 281 = 60 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower61 : (4110873854 / 1000000000 : ℝ) ≤ Real.log (61 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (29 / 93 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (29 / 93 : ℝ)) / (1 - (29 / 93 : ℝ)) =
    (61 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower61 : (1413635614 / 1000000000 : ℝ) ≤ Real.log (4110873854 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (110873854 / 8110873854 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (110873854 / 8110873854 : ℝ)) / (1 - (110873854 / 8110873854 : ℝ)) =
    (4110873854 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt313 : Nat.primeCounting 313 = 65 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower66 : (4189654732 / 1000000000 : ℝ) ≤ Real.log (66 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (2 / 130 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (2 / 130 : ℝ)) / (1 - (2 / 130 : ℝ)) =
    (66 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower66 : (1432618319 / 1000000000 : ℝ) ≤ Real.log (4189654732 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (189654732 / 8189654732 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (189654732 / 8189654732 : ℝ)) / (1 - (189654732 / 8189654732 : ℝ)) =
    (4189654732 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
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
private theorem countAt359 : Nat.primeCounting 359 = 72 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower73 : (4290459431 / 1000000000 : ℝ) ≤ Real.log (73 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (9 / 137 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (9 / 137 : ℝ)) / (1 - (9 / 137 : ℝ)) =
    (73 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower73 : (1456393812 / 1000000000 : ℝ) ≤ Real.log (4290459431 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (290459431 / 8290459431 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (290459431 / 8290459431 : ℝ)) / (1 - (290459431 / 8290459431 : ℝ)) =
    (4290459431 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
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
private theorem countAt421 : Nat.primeCounting 421 = 82 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower83 : (4418840597 / 1000000000 : ℝ) ≤ Real.log (83 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (19 / 147 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (19 / 147 : ℝ)) / (1 - (19 / 147 : ℝ)) =
    (83 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower83 : (1485877345 / 1000000000 : ℝ) ≤ Real.log (4418840597 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (418840597 / 8418840597 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (418840597 / 8418840597 : ℝ)) / (1 - (418840597 / 8418840597 : ℝ)) =
    (4418840597 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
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
private theorem countAt487 : Nat.primeCounting 487 = 93 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower94 : (4543294772 / 1000000000 : ℝ) ≤ Real.log (94 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (30 / 158 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (30 / 158 : ℝ)) / (1 - (30 / 158 : ℝ)) =
    (94 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower94 : (1513652461 / 1000000000 : ℝ) ≤ Real.log (4543294772 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (543294772 / 8543294772 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (543294772 / 8543294772 : ℝ)) / (1 - (543294772 / 8543294772 : ℝ)) =
    (4543294772 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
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
private theorem countAt571 : Nat.primeCounting 571 = 105 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower106 : (4663439084 / 1000000000 : ℝ) ≤ Real.log (106 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (42 / 170 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (42 / 170 : ℝ)) / (1 - (42 / 170 : ℝ)) =
    (106 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower106 : (1539753168 / 1000000000 : ℝ) ≤ Real.log (4663439084 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (663439084 / 8663439084 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (663439084 / 8663439084 : ℝ)) / (1 - (663439084 / 8663439084 : ℝ)) =
    (4663439084 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt607 : Nat.primeCounting 607 = 111 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower112 : (4718498861 / 1000000000 : ℝ) ≤ Real.log (112 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (48 / 176 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (48 / 176 : ℝ)) / (1 - (48 / 176 : ℝ)) =
    (112 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower112 : (1551490703 / 1000000000 : ℝ) ≤ Real.log (4718498861 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (718498861 / 8718498861 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (718498861 / 8718498861 : ℝ)) / (1 - (718498861 / 8718498861 : ℝ)) =
    (4718498861 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt653 : Nat.primeCounting 653 = 119 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower120 : (4787491732 / 1000000000 : ℝ) ≤ Real.log (120 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (56 / 184 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (56 / 184 : ℝ)) / (1 - (56 / 184 : ℝ)) =
    (120 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower120 : (1566006619 / 1000000000 : ℝ) ≤ Real.log (4787491732 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (787491732 / 8787491732 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (787491732 / 8787491732 : ℝ)) / (1 - (787491732 / 8787491732 : ℝ)) =
    (4787491732 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt709 : Nat.primeCounting 709 = 127 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower128 : (4852030253 / 1000000000 : ℝ) ≤ Real.log (128 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (0 / 256 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 256 : ℝ)) / (1 - (0 / 256 : ℝ)) =
    (128 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower128 : (1579397218 / 1000000000 : ℝ) ≤ Real.log (4852030253 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (852030253 / 8852030253 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (852030253 / 8852030253 : ℝ)) / (1 - (852030253 / 8852030253 : ℝ)) =
    (4852030253 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt761 : Nat.primeCounting 761 = 135 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower136 : (4912654875 / 1000000000 : ℝ) ≤ Real.log (136 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (8 / 264 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 264 : ℝ)) / (1 - (8 / 264 : ℝ)) =
    (136 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower136 : (1591814495 / 1000000000 : ℝ) ≤ Real.log (4912654875 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (912654875 / 8912654875 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (912654875 / 8912654875 : ℝ)) / (1 - (912654875 / 8912654875 : ℝ)) =
    (4912654875 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt823 : Nat.primeCounting 823 = 143 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower144 : (4969813289 / 1000000000 : ℝ) ≤ Real.log (144 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (16 / 272 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (16 / 272 : ℝ)) / (1 - (16 / 272 : ℝ)) =
    (144 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower144 : (1603382263 / 1000000000 : ℝ) ≤ Real.log (4969813289 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (969813289 / 8969813289 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (969813289 / 8969813289 : ℝ)) / (1 - (969813289 / 8969813289 : ℝ)) =
    (4969813289 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt883 : Nat.primeCounting 883 = 153 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower154 : (5036952592 / 1000000000 : ℝ) ≤ Real.log (154 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (26 / 282 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (26 / 282 : ℝ)) / (1 - (26 / 282 : ℝ)) =
    (154 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower154 : (1616801246 / 1000000000 : ℝ) ≤ Real.log (5036952592 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1036952592 / 9036952592 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1036952592 / 9036952592 : ℝ)) / (1 - (1036952592 / 9036952592 : ℝ)) =
    (5036952592 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt953 : Nat.primeCounting 953 = 162 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower163 : (5093750190 / 1000000000 : ℝ) ≤ Real.log (163 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (35 / 291 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (35 / 291 : ℝ)) / (1 - (35 / 291 : ℝ)) =
    (163 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower163 : (1628014327 / 1000000000 : ℝ) ≤ Real.log (5093750190 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1093750190 / 9093750190 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1093750190 / 9093750190 : ℝ)) / (1 - (1093750190 / 9093750190 : ℝ)) =
    (5093750190 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt1021 : Nat.primeCounting 1021 = 172 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower173 : (5153291584 / 1000000000 : ℝ) ≤ Real.log (173 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (45 / 301 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (45 / 301 : ℝ)) / (1 - (45 / 301 : ℝ)) =
    (173 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower173 : (1639635645 / 1000000000 : ℝ) ≤ Real.log (5153291584 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1153291584 / 9153291584 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1153291584 / 9153291584 : ℝ)) / (1 - (1153291584 / 9153291584 : ℝ)) =
    (5153291584 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt1097 : Nat.primeCounting 1097 = 184 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower185 : (5220355815 / 1000000000 : ℝ) ≤ Real.log (185 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (57 / 313 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (57 / 313 : ℝ)) / (1 - (57 / 313 : ℝ)) =
    (185 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower185 : (1652565555 / 1000000000 : ℝ) ≤ Real.log (5220355815 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1220355815 / 9220355815 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1220355815 / 9220355815 : ℝ)) / (1 - (1220355815 / 9220355815 : ℝ)) =
    (5220355815 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt1187 : Nat.primeCounting 1187 = 195 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logLower196 : (5278114649 / 1000000000 : ℝ) ≤ Real.log (196 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (68 / 324 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (68 / 324 : ℝ)) / (1 - (68 / 324 : ℝ)) =
    (196 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower196 : (1663568951 / 1000000000 : ℝ) ≤ Real.log (5278114649 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1278114649 / 9278114649 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1278114649 / 9278114649 : ℝ)) / (1 - (1278114649 / 9278114649 : ℝ)) =
    (5278114649 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt1223 : Nat.primeCounting 1223 = 200 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

theorem target_bound : target_pred (725011/1000000) := by
  intro n p ⟨hlo, hhi, _, hprime, hcount⟩
  rw [countIcc] at hcount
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
  by_cases hend : n ≤ 13
  · exact fromBlock (a := 13) (by omega) hend (by norm_num)
      hprime hcount countAt41 logLower13 loglogLower13 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 14
  · exact fromBlock (a := 14) (by omega) hend (by norm_num)
      hprime hcount countAt43 logLower14 loglogLower14 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 15
  · exact fromBlock (a := 15) (by omega) hend (by norm_num)
      hprime hcount countAt47 logLower15 loglogLower15 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 16
  · exact fromBlock (a := 16) (by omega) hend (by norm_num)
      hprime hcount countAt53 logLower16 loglogLower16 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 18
  · exact fromBlock (a := 17) (by omega) hend (by norm_num)
      hprime hcount countAt61 logLower17 loglogLower17 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 19
  · exact fromBlock (a := 19) (by omega) hend (by norm_num)
      hprime hcount countAt67 logLower19 loglogLower19 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 21
  · exact fromBlock (a := 20) (by omega) hend (by norm_num)
      hprime hcount countAt73 logLower20 loglogLower20 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 23
  · exact fromBlock (a := 22) (by omega) hend (by norm_num)
      hprime hcount countAt83 logLower22 loglogLower22 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 24
  · exact fromBlock (a := 24) (by omega) hend (by norm_num)
      hprime hcount countAt89 logLower24 loglogLower24 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 26
  · exact fromBlock (a := 25) (by omega) hend (by norm_num)
      hprime hcount countAt101 logLower25 loglogLower25 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 29
  · exact fromBlock (a := 27) (by omega) hend (by norm_num)
      hprime hcount countAt109 logLower27 loglogLower27 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 31
  · exact fromBlock (a := 30) (by omega) hend (by norm_num)
      hprime hcount countAt127 logLower30 loglogLower30 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 34
  · exact fromBlock (a := 32) (by omega) hend (by norm_num)
      hprime hcount countAt139 logLower32 loglogLower32 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 36
  · exact fromBlock (a := 35) (by omega) hend (by norm_num)
      hprime hcount countAt151 logLower35 loglogLower35 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 39
  · exact fromBlock (a := 37) (by omega) hend (by norm_num)
      hprime hcount countAt167 logLower37 loglogLower37 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 42
  · exact fromBlock (a := 40) (by omega) hend (by norm_num)
      hprime hcount countAt181 logLower40 loglogLower40 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 46
  · exact fromBlock (a := 43) (by omega) hend (by norm_num)
      hprime hcount countAt199 logLower43 loglogLower43 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 48
  · exact fromBlock (a := 47) (by omega) hend (by norm_num)
      hprime hcount countAt223 logLower47 loglogLower47 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 51
  · exact fromBlock (a := 49) (by omega) hend (by norm_num)
      hprime hcount countAt233 logLower49 loglogLower49 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 55
  · exact fromBlock (a := 52) (by omega) hend (by norm_num)
      hprime hcount countAt257 logLower52 loglogLower52 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 60
  · exact fromBlock (a := 56) (by omega) hend (by norm_num)
      hprime hcount countAt281 logLower56 loglogLower56 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 65
  · exact fromBlock (a := 61) (by omega) hend (by norm_num)
      hprime hcount countAt313 logLower61 loglogLower61 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 68
  · exact fromBlock (a := 66) (by omega) hend (by norm_num)
      hprime hcount countAt337 logLower66 loglogLower66 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 72
  · exact fromBlock (a := 69) (by omega) hend (by norm_num)
      hprime hcount countAt359 logLower69 loglogLower69 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 77
  · exact fromBlock (a := 73) (by omega) hend (by norm_num)
      hprime hcount countAt389 logLower73 loglogLower73 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 82
  · exact fromBlock (a := 78) (by omega) hend (by norm_num)
      hprime hcount countAt421 logLower78 loglogLower78 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 87
  · exact fromBlock (a := 83) (by omega) hend (by norm_num)
      hprime hcount countAt449 logLower83 loglogLower83 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 93
  · exact fromBlock (a := 88) (by omega) hend (by norm_num)
      hprime hcount countAt487 logLower88 loglogLower88 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 99
  · exact fromBlock (a := 94) (by omega) hend (by norm_num)
      hprime hcount countAt523 logLower94 loglogLower94 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 105
  · exact fromBlock (a := 100) (by omega) hend (by norm_num)
      hprime hcount countAt571 logLower100 loglogLower100 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 111
  · exact fromBlock (a := 106) (by omega) hend (by norm_num)
      hprime hcount countAt607 logLower106 loglogLower106 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 119
  · exact fromBlock (a := 112) (by omega) hend (by norm_num)
      hprime hcount countAt653 logLower112 loglogLower112 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 127
  · exact fromBlock (a := 120) (by omega) hend (by norm_num)
      hprime hcount countAt709 logLower120 loglogLower120 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 135
  · exact fromBlock (a := 128) (by omega) hend (by norm_num)
      hprime hcount countAt761 logLower128 loglogLower128 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 143
  · exact fromBlock (a := 136) (by omega) hend (by norm_num)
      hprime hcount countAt823 logLower136 loglogLower136 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 153
  · exact fromBlock (a := 144) (by omega) hend (by norm_num)
      hprime hcount countAt883 logLower144 loglogLower144 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 162
  · exact fromBlock (a := 154) (by omega) hend (by norm_num)
      hprime hcount countAt953 logLower154 loglogLower154 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 172
  · exact fromBlock (a := 163) (by omega) hend (by norm_num)
      hprime hcount countAt1021 logLower163 loglogLower163 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 184
  · exact fromBlock (a := 173) (by omega) hend (by norm_num)
      hprime hcount countAt1097 logLower173 loglogLower173 (by norm_num) (by norm_num) (by norm_num)
  by_cases hend : n ≤ 195
  · exact fromBlock (a := 185) (by omega) hend (by norm_num)
      hprime hcount countAt1187 logLower185 loglogLower185 (by norm_num) (by norm_num) (by norm_num)
  exact fromBlock (a := 196) (by omega) hhi (by norm_num)
      hprime hcount countAt1223 logLower196 loglogLower196 (by norm_num) (by norm_num) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
