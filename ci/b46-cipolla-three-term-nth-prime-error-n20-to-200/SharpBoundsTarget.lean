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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ci/b46-cipolla-three-term-nth-prime-error-n20-to-200/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Cipolla Three-Term n-th Prime Remainder max_{20≤n≤200} |p_n − n(log n + log log n − 1)| / (n log log n / log n) ≤ C (`max_{20 <= n <= 200} |p_n - n*(log n + log log n - 1)| / (n * log log n / log n) <= C  (2 -> sharp 1.3549525...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 20 200, ∀ p ∈ Finset.Icc 2 1300, Nat.Prime p → (((Finset.Icc 2 p).filter Nat.Prime).card) = n → |(p : ℝ) - (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1)| / ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ C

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

private theorem fromBlock {a m n p q r : ℕ} {l k u v : ℝ}
    (ha : a ≤ n) (hm : n ≤ m) (ha0 : 0 < (a : ℝ)) (hq : q.Prime) (hp : p.Prime)
    (hc : Nat.primeCounting p = n) (hqCount : Nat.primeCounting q = a) (hrCount : Nat.primeCounting r = m)
    (hl : l ≤ Real.log a) (hk : k ≤ Real.log l) (hu : Real.log m ≤ u) (hv : Real.log u ≤ v)
    (hl0 : 0 < l) (hk0 : 0 < k) (hu0 : 0 < u) (hpos : 0 ≤ l + k - 1)
    (hupper : (r : ℝ) - (a : ℝ) * (l + k - 1) ≤ (1354954/1000000 : ℝ) * ((a : ℝ) * k / u))
    (hlower : (m : ℝ) * (u + v - 1) - (q : ℝ) ≤ (1354954/1000000 : ℝ) * ((a : ℝ) * k / u)) :
    |(p : ℝ) - (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1)| /
      ((n : ℝ) * Real.log (Real.log n) / Real.log n) ≤ (1354954/1000000 : ℝ) := by
  have hpq : (q : ℝ) ≤ p := by exact_mod_cast primeLeOfCount (q := p) hq (by omega)
  have hpr : (p : ℝ) ≤ r := by exact_mod_cast primeLeOfCount (q := r) hp (by omega)
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
  have han : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hn0 := ha0.trans_le han
  have hlogL := hl.trans (Real.log_le_log ha0 han)
  have hlogU := (Real.log_le_log hn0 hnm).trans hu
  have hlog0 := hl0.trans_le hlogL
  have hloglogL := hk.trans (Real.log_le_log hl0 hlogL)
  have hloglogU := (Real.log_le_log hlog0 hlogU).trans hv
  have hloglog0 := hk0.trans_le hloglogL
  have hterm0 : 0 ≤ Real.log n + Real.log (Real.log n) - 1 := by linarith only [hpos, hlogL, hloglogL]
  have htermL : (a : ℝ) * (l + k - 1) ≤ (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1) :=
    mul_le_mul han (by linarith only [hlogL, hloglogL]) hpos hn0.le
  have htermU : (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1) ≤ (m : ℝ) * (u + v - 1) :=
    mul_le_mul hnm (by linarith only [hlogU, hloglogU]) hterm0 (hn0.trans_le hnm).le
  have hdenpos : 0 < (n : ℝ) * Real.log (Real.log n) / Real.log n :=
    div_pos (mul_pos hn0 hloglog0) hlog0
  have hden : (a : ℝ) * k / u ≤ (n : ℝ) * Real.log (Real.log n) / Real.log n := by
    rw [le_div_iff₀ hlog0]
    calc
      _ ≤ ((a : ℝ) * k / u) * u :=
        mul_le_mul_of_nonneg_left hlogU (div_nonneg (mul_nonneg ha0.le hk0.le) hu0.le)
      _ = (a : ℝ) * k := div_mul_cancel₀ _ hu0.ne'
      _ ≤ _ := mul_le_mul han hloglogL hk0.le hn0.le
  apply (div_le_iff₀ hdenpos).mpr
  refine (abs_le.mpr ⟨?_, ?_⟩).trans (mul_le_mul_of_nonneg_left hden (by norm_num))
  · linarith only [hlower, hpq, htermU]
  · linarith only [hupper, hpr, htermL]

set_option maxRecDepth 4096 in
private theorem countAt20 : Nat.primeCounting 71 = 20 :=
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

private theorem logLower20 : (2995732263 / 1000000000 : ℝ) ≤ Real.log (20 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (4 / 36 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (4 / 36 : ℝ)) / (1 - (4 / 36 : ℝ)) =
    (20 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower20 : (1097188686 / 1000000000 : ℝ) ≤ Real.log (2995732263 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (995732263 / 4995732263 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (995732263 / 4995732263 : ℝ)) / (1 - (995732263 / 4995732263 : ℝ)) =
    (2995732263 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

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

private theorem logLower21 : (3044522427 / 1000000000 : ℝ) ≤ Real.log (21 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (5 / 37 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 37 : ℝ)) / (1 - (5 / 37 : ℝ)) =
    (21 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower21 : (1113344040 / 1000000000 : ℝ) ≤ Real.log (3044522427 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1044522427 / 5044522427 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1044522427 / 5044522427 : ℝ)) / (1 - (1044522427 / 5044522427 : ℝ)) =
    (3044522427 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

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

private theorem logLower22 : (3091042443 / 1000000000 : ℝ) ≤ Real.log (22 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (6 / 38 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (6 / 38 : ℝ)) / (1 - (6 / 38 : ℝ)) =
    (22 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower22 : (1128508384 / 1000000000 : ℝ) ≤ Real.log (3091042443 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1091042443 / 5091042443 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1091042443 / 5091042443 : ℝ)) / (1 - (1091042443 / 5091042443 : ℝ)) =
    (3091042443 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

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

private theorem logLower23 : (3135494205 / 1000000000 : ℝ) ≤ Real.log (23 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (7 / 39 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7 / 39 : ℝ)) / (1 - (7 / 39 : ℝ)) =
    (23 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower23 : (1142786792 / 1000000000 : ℝ) ≤ Real.log (3135494205 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1135494205 / 5135494205 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1135494205 / 5135494205 : ℝ)) / (1 - (1135494205 / 5135494205 : ℝ)) =
    (3135494205 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt24 : Nat.primeCounting 89 = 24 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper24 : (3178053841 / 1000000000 : ℝ) ≥ Real.log (24 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (8 / 40 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 40 : ℝ)) / (1 - (8 / 40 : ℝ)) =
    (24 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper24 : (1156269020 / 1000000000 : ℝ) ≥ Real.log (3178053841 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1178053841 / 5178053841 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1178053841 / 5178053841 : ℝ)) / (1 - (1178053841 / 5178053841 : ℝ)) =
    (3178053841 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower24 : (3178053820 / 1000000000 : ℝ) ≤ Real.log (24 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (8 / 40 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 40 : ℝ)) / (1 - (8 / 40 : ℝ)) =
    (24 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower24 : (1156268993 / 1000000000 : ℝ) ≤ Real.log (3178053820 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1178053820 / 5178053820 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1178053820 / 5178053820 : ℝ)) / (1 - (1178053820 / 5178053820 : ℝ)) =
    (3178053820 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt25 : Nat.primeCounting 97 = 25 :=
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

private theorem logLower25 : (3218875814 / 1000000000 : ℝ) ≤ Real.log (25 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (9 / 41 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (9 / 41 : ℝ)) / (1 - (9 / 41 : ℝ)) =
    (25 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower25 : (1169032162 / 1000000000 : ℝ) ≤ Real.log (3218875814 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1218875814 / 5218875814 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1218875814 / 5218875814 : ℝ)) / (1 - (1218875814 / 5218875814 : ℝ)) =
    (3218875814 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt26 : Nat.primeCounting 101 = 26 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper26 : (3258096549 / 1000000000 : ℝ) ≥ Real.log (26 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (10 / 42 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (10 / 42 : ℝ)) / (1 - (10 / 42 : ℝ)) =
    (26 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper26 : (1181143155 / 1000000000 : ℝ) ≥ Real.log (3258096549 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1258096549 / 5258096549 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1258096549 / 5258096549 : ℝ)) / (1 - (1258096549 / 5258096549 : ℝ)) =
    (3258096549 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower26 : (3258096528 / 1000000000 : ℝ) ≤ Real.log (26 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (10 / 42 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (10 / 42 : ℝ)) / (1 - (10 / 42 : ℝ)) =
    (26 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower26 : (1181143127 / 1000000000 : ℝ) ≤ Real.log (3258096528 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1258096528 / 5258096528 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1258096528 / 5258096528 : ℝ)) / (1 - (1258096528 / 5258096528 : ℝ)) =
    (3258096528 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt27 : Nat.primeCounting 103 = 27 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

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

private theorem logLower27 : (3295836856 / 1000000000 : ℝ) ≤ Real.log (27 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (11 / 43 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 43 : ℝ)) / (1 - (11 / 43 : ℝ)) =
    (27 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower27 : (1192660103 / 1000000000 : ℝ) ≤ Real.log (3295836856 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1295836856 / 5295836856 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1295836856 / 5295836856 : ℝ)) / (1 - (1295836856 / 5295836856 : ℝ)) =
    (3295836856 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt29 : Nat.primeCounting 109 = 29 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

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

private theorem logLower29 : (3367295819 / 1000000000 : ℝ) ≤ Real.log (29 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (13 / 45 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (13 / 45 : ℝ)) / (1 - (13 / 45 : ℝ)) =
    (29 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower29 : (1214109984 / 1000000000 : ℝ) ≤ Real.log (3367295819 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1367295819 / 5367295819 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1367295819 / 5367295819 : ℝ)) / (1 - (1367295819 / 5367295819 : ℝ)) =
    (3367295819 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt31 : Nat.primeCounting 127 = 31 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper31 : (3433987215 / 1000000000 : ℝ) ≥ Real.log (31 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (15 / 47 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (15 / 47 : ℝ)) / (1 - (15 / 47 : ℝ)) =
    (31 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper31 : (1233722050 / 1000000000 : ℝ) ≥ Real.log (3433987215 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1433987215 / 5433987215 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1433987215 / 5433987215 : ℝ)) / (1 - (1433987215 / 5433987215 : ℝ)) =
    (3433987215 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower31 : (3433987194 / 1000000000 : ℝ) ≤ Real.log (31 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (15 / 47 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (15 / 47 : ℝ)) / (1 - (15 / 47 : ℝ)) =
    (31 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower31 : (1233722023 / 1000000000 : ℝ) ≤ Real.log (3433987194 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1433987194 / 5433987194 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1433987194 / 5433987194 : ℝ)) / (1 - (1433987194 / 5433987194 : ℝ)) =
    (3433987194 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt32 : Nat.primeCounting 131 = 32 :=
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

private theorem logLower32 : (3465735892 / 1000000000 : ℝ) ≤ Real.log (32 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (0 / 64 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 64 : ℝ)) / (1 - (0 / 64 : ℝ)) =
    (32 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower32 : (1242924978 / 1000000000 : ℝ) ≤ Real.log (3465735892 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1465735892 / 5465735892 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1465735892 / 5465735892 : ℝ)) / (1 - (1465735892 / 5465735892 : ℝ)) =
    (3465735892 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt33 : Nat.primeCounting 137 = 33 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt34 : Nat.primeCounting 139 = 34 :=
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

private theorem logLower33 : (3496507551 / 1000000000 : ℝ) ≤ Real.log (33 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 65 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1 / 65 : ℝ)) / (1 - (1 / 65 : ℝ)) =
    (33 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower33 : (1251764617 / 1000000000 : ℝ) ≤ Real.log (3496507551 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1496507551 / 5496507551 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1496507551 / 5496507551 : ℝ)) / (1 - (1496507551 / 5496507551 : ℝ)) =
    (3496507551 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt35 : Nat.primeCounting 149 = 35 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper35 : (3555348072 / 1000000000 : ℝ) ≥ Real.log (35 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (3 / 67 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 67 : ℝ)) / (1 - (3 / 67 : ℝ)) =
    (35 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper35 : (1268452980 / 1000000000 : ℝ) ≥ Real.log (3555348072 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1555348072 / 5555348072 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1555348072 / 5555348072 : ℝ)) / (1 - (1555348072 / 5555348072 : ℝ)) =
    (3555348072 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower35 : (3555348051 / 1000000000 : ℝ) ≤ Real.log (35 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (3 / 67 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 67 : ℝ)) / (1 - (3 / 67 : ℝ)) =
    (35 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower35 : (1268452953 / 1000000000 : ℝ) ≤ Real.log (3555348051 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1555348051 / 5555348051 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1555348051 / 5555348051 : ℝ)) / (1 - (1555348051 / 5555348051 : ℝ)) =
    (3555348051 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt36 : Nat.primeCounting 151 = 36 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper36 : (3583518949 / 1000000000 : ℝ) ≥ Real.log (36 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (4 / 68 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (4 / 68 : ℝ)) / (1 - (4 / 68 : ℝ)) =
    (36 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper36 : (1276345275 / 1000000000 : ℝ) ≥ Real.log (3583518949 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1583518949 / 5583518949 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1583518949 / 5583518949 : ℝ)) / (1 - (1583518949 / 5583518949 : ℝ)) =
    (3583518949 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower36 : (3583518928 / 1000000000 : ℝ) ≤ Real.log (36 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (4 / 68 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (4 / 68 : ℝ)) / (1 - (4 / 68 : ℝ)) =
    (36 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower36 : (1276345248 / 1000000000 : ℝ) ≤ Real.log (3583518928 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1583518928 / 5583518928 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1583518928 / 5583518928 : ℝ)) / (1 - (1583518928 / 5583518928 : ℝ)) =
    (3583518928 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt37 : Nat.primeCounting 157 = 37 :=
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

private theorem logLower37 : (3610917902 / 1000000000 : ℝ) ≤ Real.log (37 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (5 / 69 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 69 : ℝ)) / (1 - (5 / 69 : ℝ)) =
    (37 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower37 : (1283961996 / 1000000000 : ℝ) ≤ Real.log (3610917902 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1610917902 / 5610917902 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1610917902 / 5610917902 : ℝ)) / (1 - (1610917902 / 5610917902 : ℝ)) =
    (3610917902 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt38 : Nat.primeCounting 163 = 38 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt39 : Nat.primeCounting 167 = 39 :=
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

private theorem logLower38 : (3637586149 / 1000000000 : ℝ) ≤ Real.log (38 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (6 / 70 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (6 / 70 : ℝ)) / (1 - (6 / 70 : ℝ)) =
    (38 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower38 : (1291320305 / 1000000000 : ℝ) ≤ Real.log (3637586149 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1637586149 / 5637586149 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1637586149 / 5637586149 : ℝ)) / (1 - (1637586149 / 5637586149 : ℝ)) =
    (3637586149 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt40 : Nat.primeCounting 173 = 40 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper40 : (3688879465 / 1000000000 : ℝ) ≥ Real.log (40 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (8 / 72 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 72 : ℝ)) / (1 - (8 / 72 : ℝ)) =
    (40 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper40 : (1305322754 / 1000000000 : ℝ) ≥ Real.log (3688879465 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1688879465 / 5688879465 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1688879465 / 5688879465 : ℝ)) / (1 - (1688879465 / 5688879465 : ℝ)) =
    (3688879465 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower40 : (3688879444 / 1000000000 : ℝ) ≤ Real.log (40 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (8 / 72 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 72 : ℝ)) / (1 - (8 / 72 : ℝ)) =
    (40 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower40 : (1305322728 / 1000000000 : ℝ) ≤ Real.log (3688879444 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1688879444 / 5688879444 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1688879444 / 5688879444 : ℝ)) / (1 - (1688879444 / 5688879444 : ℝ)) =
    (3688879444 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt41 : Nat.primeCounting 179 = 41 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt42 : Nat.primeCounting 181 = 42 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper42 : (3737669629 / 1000000000 : ℝ) ≥ Real.log (42 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (10 / 74 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (10 / 74 : ℝ)) / (1 - (10 / 74 : ℝ)) =
    (42 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper42 : (1318462334 / 1000000000 : ℝ) ≥ Real.log (3737669629 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1737669629 / 5737669629 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1737669629 / 5737669629 : ℝ)) / (1 - (1737669629 / 5737669629 : ℝ)) =
    (3737669629 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower41 : (3713572056 / 1000000000 : ℝ) ≤ Real.log (41 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (9 / 73 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (9 / 73 : ℝ)) / (1 - (9 / 73 : ℝ)) =
    (41 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower41 : (1311994221 / 1000000000 : ℝ) ≤ Real.log (3713572056 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1713572056 / 5713572056 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1713572056 / 5713572056 : ℝ)) / (1 - (1713572056 / 5713572056 : ℝ)) =
    (3713572056 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt43 : Nat.primeCounting 191 = 43 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt44 : Nat.primeCounting 193 = 44 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper44 : (3784189644 / 1000000000 : ℝ) ≥ Real.log (44 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (12 / 76 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (12 / 76 : ℝ)) / (1 - (12 / 76 : ℝ)) =
    (44 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper44 : (1330831778 / 1000000000 : ℝ) ≥ Real.log (3784189644 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1784189644 / 5784189644 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1784189644 / 5784189644 : ℝ)) / (1 - (1784189644 / 5784189644 : ℝ)) =
    (3784189644 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower43 : (3761200105 / 1000000000 : ℝ) ≤ Real.log (43 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (11 / 75 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 75 : ℝ)) / (1 - (11 / 75 : ℝ)) =
    (43 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower43 : (1324738073 / 1000000000 : ℝ) ≤ Real.log (3761200105 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1761200105 / 5761200105 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1761200105 / 5761200105 : ℝ)) / (1 - (1761200105 / 5761200105 : ℝ)) =
    (3761200105 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt45 : Nat.primeCounting 197 = 45 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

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

private theorem logLower45 : (3806662479 / 1000000000 : ℝ) ≤ Real.log (45 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (13 / 77 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (13 / 77 : ℝ)) / (1 - (13 / 77 : ℝ)) =
    (45 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower45 : (1336752805 / 1000000000 : ℝ) ≤ Real.log (3806662479 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1806662479 / 5806662479 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1806662479 / 5806662479 : ℝ)) / (1 - (1806662479 / 5806662479 : ℝ)) =
    (3806662479 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt47 : Nat.primeCounting 211 = 47 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper47 : (3850147612 / 1000000000 : ℝ) ≥ Real.log (47 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (15 / 79 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (15 / 79 : ℝ)) / (1 - (15 / 79 : ℝ)) =
    (47 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper47 : (1348111499 / 1000000000 : ℝ) ≥ Real.log (3850147612 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1850147612 / 5850147612 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1850147612 / 5850147612 : ℝ)) / (1 - (1850147612 / 5850147612 : ℝ)) =
    (3850147612 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower47 : (3850147591 / 1000000000 : ℝ) ≤ Real.log (47 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (15 / 79 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (15 / 79 : ℝ)) / (1 - (15 / 79 : ℝ)) =
    (47 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower47 : (1348111472 / 1000000000 : ℝ) ≤ Real.log (3850147591 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1850147591 / 5850147591 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1850147591 / 5850147591 : ℝ)) / (1 - (1850147591 / 5850147591 : ℝ)) =
    (3850147591 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt48 : Nat.primeCounting 223 = 48 :=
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

private theorem logLower48 : (3871201000 / 1000000000 : ℝ) ≤ Real.log (48 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (16 / 80 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (16 / 80 : ℝ)) / (1 - (16 / 80 : ℝ)) =
    (48 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower48 : (1353564784 / 1000000000 : ℝ) ≤ Real.log (3871201000 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1871201000 / 5871201000 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1871201000 / 5871201000 : ℝ)) / (1 - (1871201000 / 5871201000 : ℝ)) =
    (3871201000 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt49 : Nat.primeCounting 227 = 49 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt50 : Nat.primeCounting 229 = 50 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper50 : (3912023016 / 1000000000 : ℝ) ≥ Real.log (50 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (18 / 82 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (18 / 82 : ℝ)) / (1 - (18 / 82 : ℝ)) =
    (50 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper50 : (1364054646 / 1000000000 : ℝ) ≥ Real.log (3912023016 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1912023016 / 5912023016 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1912023016 / 5912023016 : ℝ)) / (1 - (1912023016 / 5912023016 : ℝ)) =
    (3912023016 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower49 : (3891820288 / 1000000000 : ℝ) ≤ Real.log (49 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (17 / 81 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (17 / 81 : ℝ)) / (1 - (17 / 81 : ℝ)) =
    (49 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower49 : (1358876978 / 1000000000 : ℝ) ≤ Real.log (3891820288 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1891820288 / 5891820288 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1891820288 / 5891820288 : ℝ)) / (1 - (1891820288 / 5891820288 : ℝ)) =
    (3891820288 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt51 : Nat.primeCounting 233 = 51 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt53 : Nat.primeCounting 241 = 53 :=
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

private theorem logLower51 : (3931825622 / 1000000000 : ℝ) ≤ Real.log (51 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (19 / 83 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (19 / 83 : ℝ)) / (1 - (19 / 83 : ℝ)) =
    (51 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower51 : (1369103842 / 1000000000 : ℝ) ≤ Real.log (3931825622 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1931825622 / 5931825622 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1931825622 / 5931825622 : ℝ)) / (1 - (1931825622 / 5931825622 : ℝ)) =
    (3931825622 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt54 : Nat.primeCounting 251 = 54 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt55 : Nat.primeCounting 257 = 55 :=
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

private theorem logLower54 : (3988984036 / 1000000000 : ℝ) ≤ Real.log (54 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (22 / 86 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (22 / 86 : ℝ)) / (1 - (22 / 86 : ℝ)) =
    (54 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower54 : (1383536560 / 1000000000 : ℝ) ≤ Real.log (3988984036 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1988984036 / 5988984036 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1988984036 / 5988984036 : ℝ)) / (1 - (1988984036 / 5988984036 : ℝ)) =
    (3988984036 / 1000000000 : ℝ) / 2 ^ 1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt56 : Nat.primeCounting 263 = 56 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt58 : Nat.primeCounting 271 = 58 :=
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

private theorem logLower56 : (4025351680 / 1000000000 : ℝ) ≤ Real.log (56 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (24 / 88 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (24 / 88 : ℝ)) / (1 - (24 / 88 : ℝ)) =
    (56 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower56 : (1392612270 / 1000000000 : ℝ) ≤ Real.log (4025351680 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (25351680 / 8025351680 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (25351680 / 8025351680 : ℝ)) / (1 - (25351680 / 8025351680 : ℝ)) =
    (4025351680 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt59 : Nat.primeCounting 277 = 59 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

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

private theorem logLower59 : (4077537433 / 1000000000 : ℝ) ≤ Real.log (59 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (27 / 91 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (27 / 91 : ℝ)) / (1 - (27 / 91 : ℝ)) =
    (59 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower59 : (1405493225 / 1000000000 : ℝ) ≤ Real.log (4077537433 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (77537433 / 8077537433 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (77537433 / 8077537433 : ℝ)) / (1 - (77537433 / 8077537433 : ℝ)) =
    (4077537433 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt62 : Nat.primeCounting 293 = 62 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt63 : Nat.primeCounting 307 = 63 :=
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

private theorem logLower62 : (4127134375 / 1000000000 : ℝ) ≤ Real.log (62 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (30 / 94 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (30 / 94 : ℝ)) / (1 - (30 / 94 : ℝ)) =
    (62 : ℝ) / 2 ^ 5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower62 : (1417583300 / 1000000000 : ℝ) ≤ Real.log (4127134375 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (127134375 / 8127134375 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (127134375 / 8127134375 : ℝ)) / (1 - (127134375 / 8127134375 : ℝ)) =
    (4127134375 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt64 : Nat.primeCounting 311 = 64 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt66 : Nat.primeCounting 317 = 66 :=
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

private theorem logLower64 : (4158883073 / 1000000000 : ℝ) ≤ Real.log (64 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (0 / 128 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 128 : ℝ)) / (1 - (0 / 128 : ℝ)) =
    (64 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower64 : (1425246536 / 1000000000 : ℝ) ≤ Real.log (4158883073 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (158883073 / 8158883073 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (158883073 / 8158883073 : ℝ)) / (1 - (158883073 / 8158883073 : ℝ)) =
    (4158883073 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt67 : Nat.primeCounting 331 = 67 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt68 : Nat.primeCounting 337 = 68 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper68 : (4219507716 / 1000000000 : ℝ) ≥ Real.log (68 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (4 / 132 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (4 / 132 : ℝ)) / (1 - (4 / 132 : ℝ)) =
    (68 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper68 : (1439718477 / 1000000000 : ℝ) ≥ Real.log (4219507716 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (219507716 / 8219507716 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (219507716 / 8219507716 : ℝ)) / (1 - (219507716 / 8219507716 : ℝ)) =
    (4219507716 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower67 : (4204692609 / 1000000000 : ℝ) ≤ Real.log (67 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (3 / 131 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 131 : ℝ)) / (1 - (3 / 131 : ℝ)) =
    (67 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower67 : (1436201179 / 1000000000 : ℝ) ≤ Real.log (4204692609 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (204692609 / 8204692609 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (204692609 / 8204692609 : ℝ)) / (1 - (204692609 / 8204692609 : ℝ)) =
    (4204692609 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt69 : Nat.primeCounting 347 = 69 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt71 : Nat.primeCounting 353 = 71 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper71 : (4262679888 / 1000000000 : ℝ) ≥ Real.log (71 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (7 / 135 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7 / 135 : ℝ)) / (1 - (7 / 135 : ℝ)) =
    (71 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper71 : (1449898055 / 1000000000 : ℝ) ≥ Real.log (4262679888 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (262679888 / 8262679888 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (262679888 / 8262679888 : ℝ)) / (1 - (262679888 / 8262679888 : ℝ)) =
    (4262679888 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower69 : (4234106494 / 1000000000 : ℝ) ≤ Real.log (69 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (5 / 133 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 133 : ℝ)) / (1 - (5 / 133 : ℝ)) =
    (69 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower69 : (1443172314 / 1000000000 : ℝ) ≤ Real.log (4234106494 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (234106494 / 8234106494 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (234106494 / 8234106494 : ℝ)) / (1 - (234106494 / 8234106494 : ℝ)) =
    (4234106494 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt72 : Nat.primeCounting 359 = 72 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt74 : Nat.primeCounting 373 = 74 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper74 : (4304065104 / 1000000000 : ℝ) ≥ Real.log (74 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (10 / 138 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (10 / 138 : ℝ)) / (1 - (10 / 138 : ℝ)) =
    (74 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper74 : (1459559960 / 1000000000 : ℝ) ≥ Real.log (4304065104 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (304065104 / 8304065104 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (304065104 / 8304065104 : ℝ)) / (1 - (304065104 / 8304065104 : ℝ)) =
    (4304065104 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower72 : (4276666109 / 1000000000 : ℝ) ≤ Real.log (72 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (8 / 136 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (8 / 136 : ℝ)) / (1 - (8 / 136 : ℝ)) =
    (72 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower72 : (1453173749 / 1000000000 : ℝ) ≤ Real.log (4276666109 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (276666109 / 8276666109 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (276666109 / 8276666109 : ℝ)) / (1 - (276666109 / 8276666109 : ℝ)) =
    (4276666109 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt75 : Nat.primeCounting 379 = 75 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt77 : Nat.primeCounting 389 = 77 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper77 : (4343805432 / 1000000000 : ℝ) ≥ Real.log (77 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (13 / 141 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (13 / 141 : ℝ)) / (1 - (13 / 141 : ℝ)) =
    (77 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper77 : (1468750802 / 1000000000 : ℝ) ≥ Real.log (4343805432 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (343805432 / 8343805432 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (343805432 / 8343805432 : ℝ)) / (1 - (343805432 / 8343805432 : ℝ)) =
    (4343805432 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower75 : (4317488103 / 1000000000 : ℝ) ≤ Real.log (75 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (11 / 139 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 139 : ℝ)) / (1 - (11 / 139 : ℝ)) =
    (75 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower75 : (1462673765 / 1000000000 : ℝ) ≤ Real.log (4317488103 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (317488103 / 8317488103 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (317488103 / 8317488103 : ℝ)) / (1 - (317488103 / 8317488103 : ℝ)) =
    (4317488103 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt78 : Nat.primeCounting 397 = 78 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt80 : Nat.primeCounting 409 = 80 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper80 : (4382026645 / 1000000000 : ℝ) ≥ Real.log (80 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (16 / 144 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (16 / 144 : ℝ)) / (1 - (16 / 144 : ℝ)) =
    (80 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper80 : (1477511332 / 1000000000 : ℝ) ≥ Real.log (4382026645 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (382026645 / 8382026645 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (382026645 / 8382026645 : ℝ)) / (1 - (382026645 / 8382026645 : ℝ)) =
    (4382026645 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower78 : (4356708816 / 1000000000 : ℝ) ≤ Real.log (78 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (14 / 142 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (14 / 142 : ℝ)) / (1 - (14 / 142 : ℝ)) =
    (78 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower78 : (1471716903 / 1000000000 : ℝ) ≤ Real.log (4356708816 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (356708816 / 8356708816 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (356708816 / 8356708816 : ℝ)) / (1 - (356708816 / 8356708816 : ℝ)) =
    (4356708816 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt81 : Nat.primeCounting 419 = 81 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt83 : Nat.primeCounting 431 = 83 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper83 : (4418840618 / 1000000000 : ℝ) ≥ Real.log (83 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (19 / 147 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (19 / 147 : ℝ)) / (1 - (19 / 147 : ℝ)) =
    (83 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper83 : (1485877369 / 1000000000 : ℝ) ≥ Real.log (4418840618 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (418840618 / 8418840618 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (418840618 / 8418840618 : ℝ)) / (1 - (418840618 / 8418840618 : ℝ)) =
    (4418840618 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower81 : (4394449144 / 1000000000 : ℝ) ≤ Real.log (81 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (17 / 145 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (17 / 145 : ℝ)) / (1 - (17 / 145 : ℝ)) =
    (81 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower81 : (1480342176 / 1000000000 : ℝ) ≤ Real.log (4394449144 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (394449144 / 8394449144 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (394449144 / 8394449144 : ℝ)) / (1 - (394449144 / 8394449144 : ℝ)) =
    (4394449144 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt84 : Nat.primeCounting 433 = 84 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt87 : Nat.primeCounting 449 = 87 :=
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

private theorem logLower84 : (4430816788 / 1000000000 : ℝ) ≤ Real.log (84 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (20 / 148 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (20 / 148 : ℝ)) / (1 - (20 / 148 : ℝ)) =
    (84 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower84 : (1488583933 / 1000000000 : ℝ) ≤ Real.log (4430816788 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (430816788 / 8430816788 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (430816788 / 8430816788 : ℝ)) / (1 - (430816788 / 8430816788 : ℝ)) =
    (4430816788 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt88 : Nat.primeCounting 457 = 88 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt91 : Nat.primeCounting 467 = 91 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper91 : (4510859517 / 1000000000 : ℝ) ≥ Real.log (91 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (27 / 155 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (27 / 155 : ℝ)) / (1 - (27 / 155 : ℝ)) =
    (91 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper91 : (1506487726 / 1000000000 : ℝ) ≥ Real.log (4510859517 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (510859517 / 8510859517 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (510859517 / 8510859517 : ℝ)) / (1 - (510859517 / 8510859517 : ℝ)) =
    (4510859517 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower88 : (4477336804 / 1000000000 : ℝ) ≤ Real.log (88 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (24 / 152 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (24 / 152 : ℝ)) / (1 - (24 / 152 : ℝ)) =
    (88 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower88 : (1499028396 / 1000000000 : ℝ) ≤ Real.log (4477336804 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (477336804 / 8477336804 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (477336804 / 8477336804 : ℝ)) / (1 - (477336804 / 8477336804 : ℝ)) =
    (4477336804 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt92 : Nat.primeCounting 479 = 92 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt96 : Nat.primeCounting 503 = 96 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper96 : (4564348202 / 1000000000 : ℝ) ≥ Real.log (96 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (32 / 160 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (32 / 160 : ℝ)) / (1 - (32 / 160 : ℝ)) =
    (96 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper96 : (1518275733 / 1000000000 : ℝ) ≥ Real.log (4564348202 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (564348202 / 8564348202 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (564348202 / 8564348202 : ℝ)) / (1 - (564348202 / 8564348202 : ℝ)) =
    (4564348202 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower92 : (4521788567 / 1000000000 : ℝ) ≤ Real.log (92 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (28 / 156 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (28 / 156 : ℝ)) / (1 - (28 / 156 : ℝ)) =
    (92 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower92 : (1508907606 / 1000000000 : ℝ) ≤ Real.log (4521788567 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (521788567 / 8521788567 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (521788567 / 8521788567 : ℝ)) / (1 - (521788567 / 8521788567 : ℝ)) =
    (4521788567 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt97 : Nat.primeCounting 509 = 97 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt99 : Nat.primeCounting 523 = 99 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper99 : (4595119861 / 1000000000 : ℝ) ≥ Real.log (99 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (35 / 163 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (35 / 163 : ℝ)) / (1 - (35 / 163 : ℝ)) =
    (99 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper99 : (1524994851 / 1000000000 : ℝ) ≥ Real.log (4595119861 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (595119861 / 8595119861 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (595119861 / 8595119861 : ℝ)) / (1 - (595119861 / 8595119861 : ℝ)) =
    (4595119861 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower97 : (4574710968 / 1000000000 : ℝ) ≤ Real.log (97 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (33 / 161 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (33 / 161 : ℝ)) / (1 - (33 / 161 : ℝ)) =
    (97 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower97 : (1520543510 / 1000000000 : ℝ) ≤ Real.log (4574710968 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (574710968 / 8574710968 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (574710968 / 8574710968 : ℝ)) / (1 - (574710968 / 8574710968 : ℝ)) =
    (4574710968 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt100 : Nat.primeCounting 541 = 100 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt102 : Nat.primeCounting 557 = 102 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper102 : (4624972824 / 1000000000 : ℝ) ≥ Real.log (102 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (38 / 166 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (38 / 166 : ℝ)) / (1 - (38 / 166 : ℝ)) =
    (102 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper102 : (1531470506 / 1000000000 : ℝ) ≥ Real.log (4624972824 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (624972824 / 8624972824 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (624972824 / 8624972824 : ℝ)) / (1 - (624972824 / 8624972824 : ℝ)) =
    (4624972824 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower100 : (4605170175 / 1000000000 : ℝ) ≤ Real.log (100 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (36 / 164 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (36 / 164 : ℝ)) / (1 - (36 / 164 : ℝ)) =
    (100 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower100 : (1527179613 / 1000000000 : ℝ) ≤ Real.log (4605170175 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (605170175 / 8605170175 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (605170175 / 8605170175 : ℝ)) / (1 - (605170175 / 8605170175 : ℝ)) =
    (4605170175 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt103 : Nat.primeCounting 563 = 103 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt106 : Nat.primeCounting 577 = 106 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper106 : (4663439105 / 1000000000 : ℝ) ≥ Real.log (106 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (42 / 170 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (42 / 170 : ℝ)) / (1 - (42 / 170 : ℝ)) =
    (106 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper106 : (1539753192 / 1000000000 : ℝ) ≥ Real.log (4663439105 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (663439105 / 8663439105 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (663439105 / 8663439105 : ℝ)) / (1 - (663439105 / 8663439105 : ℝ)) =
    (4663439105 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower103 : (4634728978 / 1000000000 : ℝ) ≤ Real.log (103 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (39 / 167 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (39 / 167 : ℝ)) / (1 - (39 / 167 : ℝ)) =
    (103 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower103 : (1533577714 / 1000000000 : ℝ) ≤ Real.log (4634728978 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (634728978 / 8634728978 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (634728978 / 8634728978 : ℝ)) / (1 - (634728978 / 8634728978 : ℝ)) =
    (4634728978 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt107 : Nat.primeCounting 587 = 107 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt110 : Nat.primeCounting 601 = 110 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper110 : (4700480376 / 1000000000 : ℝ) ≥ Real.log (110 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (46 / 174 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (46 / 174 : ℝ)) / (1 - (46 / 174 : ℝ)) =
    (110 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper110 : (1547664722 / 1000000000 : ℝ) ≥ Real.log (4700480376 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (700480376 / 8700480376 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (700480376 / 8700480376 : ℝ)) / (1 - (700480376 / 8700480376 : ℝ)) =
    (4700480376 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower107 : (4672828824 / 1000000000 : ℝ) ≤ Real.log (107 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (43 / 171 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (43 / 171 : ℝ)) / (1 - (43 / 171 : ℝ)) =
    (107 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower107 : (1541764622 / 1000000000 : ℝ) ≤ Real.log (4672828824 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (672828824 / 8672828824 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (672828824 / 8672828824 : ℝ)) / (1 - (672828824 / 8672828824 : ℝ)) =
    (4672828824 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt111 : Nat.primeCounting 607 = 111 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt115 : Nat.primeCounting 631 = 115 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper115 : (4744932139 / 1000000000 : ℝ) ≥ Real.log (115 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (51 / 179 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (51 / 179 : ℝ)) / (1 - (51 / 179 : ℝ)) =
    (115 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper115 : (1557077141 / 1000000000 : ℝ) ≥ Real.log (4744932139 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (744932139 / 8744932139 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (744932139 / 8744932139 : ℝ)) / (1 - (744932139 / 8744932139 : ℝ)) =
    (4744932139 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower111 : (4709530191 / 1000000000 : ℝ) ≤ Real.log (111 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (47 / 175 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (47 / 175 : ℝ)) / (1 - (47 / 175 : ℝ)) =
    (111 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower111 : (1549588145 / 1000000000 : ℝ) ≤ Real.log (4709530191 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (709530191 / 8709530191 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (709530191 / 8709530191 : ℝ)) / (1 - (709530191 / 8709530191 : ℝ)) =
    (4709530191 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt116 : Nat.primeCounting 641 = 116 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt121 : Nat.primeCounting 661 = 121 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper121 : (4795790556 / 1000000000 : ℝ) ≥ Real.log (121 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (57 / 185 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (57 / 185 : ℝ)) / (1 - (57 / 185 : ℝ)) =
    (121 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper121 : (1567738576 / 1000000000 : ℝ) ≥ Real.log (4795790556 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (795790556 / 8795790556 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (795790556 / 8795790556 : ℝ)) / (1 - (795790556 / 8795790556 : ℝ)) =
    (4795790556 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower116 : (4753590181 / 1000000000 : ℝ) ≤ Real.log (116 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (52 / 180 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (52 / 180 : ℝ)) / (1 - (52 / 180 : ℝ)) =
    (116 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower116 : (1558900150 / 1000000000 : ℝ) ≤ Real.log (4753590181 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (753590181 / 8753590181 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (753590181 / 8753590181 : ℝ)) / (1 - (753590181 / 8753590181 : ℝ)) =
    (4753590181 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt122 : Nat.primeCounting 673 = 122 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt127 : Nat.primeCounting 709 = 127 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper127 : (4844187097 / 1000000000 : ℝ) ≥ Real.log (127 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (63 / 191 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (63 / 191 : ℝ)) / (1 - (63 / 191 : ℝ)) =
    (127 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper127 : (1577779460 / 1000000000 : ℝ) ≥ Real.log (4844187097 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (844187097 / 8844187097 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (844187097 / 8844187097 : ℝ)) / (1 - (844187097 / 8844187097 : ℝ)) =
    (4844187097 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower122 : (4804021034 / 1000000000 : ℝ) ≤ Real.log (122 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (58 / 186 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (58 / 186 : ℝ)) / (1 - (58 / 186 : ℝ)) =
    (122 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower122 : (1569453272 / 1000000000 : ℝ) ≤ Real.log (4804021034 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (804021034 / 8804021034 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (804021034 / 8804021034 : ℝ)) / (1 - (804021034 / 8804021034 : ℝ)) =
    (4804021034 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt128 : Nat.primeCounting 719 = 128 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt133 : Nat.primeCounting 751 = 133 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper133 : (4890349139 / 1000000000 : ℝ) ≥ Real.log (133 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (5 / 261 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 261 : ℝ)) / (1 - (5 / 261 : ℝ)) =
    (133 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper133 : (1587263710 / 1000000000 : ℝ) ≥ Real.log (4890349139 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (890349139 / 8890349139 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (890349139 / 8890349139 : ℝ)) / (1 - (890349139 / 8890349139 : ℝ)) =
    (4890349139 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower128 : (4852030253 / 1000000000 : ℝ) ≤ Real.log (128 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (0 / 256 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (0 / 256 : ℝ)) / (1 - (0 / 256 : ℝ)) =
    (128 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower128 : (1579397216 / 1000000000 : ℝ) ≤ Real.log (4852030253 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (852030253 / 8852030253 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (852030253 / 8852030253 : ℝ)) / (1 - (852030253 / 8852030253 : ℝ)) =
    (4852030253 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt134 : Nat.primeCounting 757 = 134 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt138 : Nat.primeCounting 787 = 138 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper138 : (4927253696 / 1000000000 : ℝ) ≥ Real.log (138 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (10 / 266 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (10 / 266 : ℝ)) / (1 - (10 / 266 : ℝ)) =
    (138 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper138 : (1594781784 / 1000000000 : ℝ) ≥ Real.log (4927253696 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (927253696 / 8927253696 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (927253696 / 8927253696 : ℝ)) / (1 - (927253696 / 8927253696 : ℝ)) =
    (4927253696 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower134 : (4897839789 / 1000000000 : ℝ) ≤ Real.log (134 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (6 / 262 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (6 / 262 : ℝ)) / (1 - (6 / 262 : ℝ)) =
    (134 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower134 : (1588794238 / 1000000000 : ℝ) ≤ Real.log (4897839789 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (897839789 / 8897839789 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (897839789 / 8897839789 : ℝ)) / (1 - (897839789 / 8897839789 : ℝ)) =
    (4897839789 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt139 : Nat.primeCounting 797 = 139 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt145 : Nat.primeCounting 829 = 145 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper145 : (4976733753 / 1000000000 : ℝ) ≥ Real.log (145 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (17 / 273 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (17 / 273 : ℝ)) / (1 - (17 / 273 : ℝ)) =
    (145 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper145 : (1604773813 / 1000000000 : ℝ) ≥ Real.log (4976733753 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (976733753 / 8976733753 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (976733753 / 8976733753 : ℝ)) / (1 - (976733753 / 8976733753 : ℝ)) =
    (4976733753 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower139 : (4934473923 / 1000000000 : ℝ) ≤ Real.log (139 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (11 / 267 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 267 : ℝ)) / (1 - (11 / 267 : ℝ)) =
    (139 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower139 : (1596246055 / 1000000000 : ℝ) ≤ Real.log (4934473923 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (934473923 / 8934473923 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (934473923 / 8934473923 : ℝ)) / (1 - (934473923 / 8934473923 : ℝ)) =
    (4934473923 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt146 : Nat.primeCounting 839 = 146 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt151 : Nat.primeCounting 877 = 151 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper151 : (5017279847 / 1000000000 : ℝ) ≥ Real.log (151 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (23 / 279 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (23 / 279 : ℝ)) / (1 - (23 / 279 : ℝ)) =
    (151 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper151 : (1612887934 / 1000000000 : ℝ) ≥ Real.log (5017279847 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1017279847 / 9017279847 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1017279847 / 9017279847 : ℝ)) / (1 - (1017279847 / 9017279847 : ℝ)) =
    (5017279847 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower146 : (4983606611 / 1000000000 : ℝ) ≤ Real.log (146 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (18 / 274 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (18 / 274 : ℝ)) / (1 - (18 / 274 : ℝ)) =
    (146 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower146 : (1606153837 / 1000000000 : ℝ) ≤ Real.log (4983606611 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (983606611 / 8983606611 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (983606611 / 8983606611 : ℝ)) / (1 - (983606611 / 8983606611 : ℝ)) =
    (4983606611 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt152 : Nat.primeCounting 881 = 152 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt157 : Nat.primeCounting 919 = 157 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper157 : (5056245816 / 1000000000 : ℝ) ≥ Real.log (157 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (29 / 285 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (29 / 285 : ℝ)) / (1 - (29 / 285 : ℝ)) =
    (157 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper157 : (1620624285 / 1000000000 : ℝ) ≥ Real.log (5056245816 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1056245816 / 9056245816 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1056245816 / 9056245816 : ℝ)) / (1 - (1056245816 / 9056245816 : ℝ)) =
    (5056245816 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower152 : (5023880510 / 1000000000 : ℝ) ≤ Real.log (152 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (24 / 280 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (24 / 280 : ℝ)) / (1 - (24 / 280 : ℝ)) =
    (152 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower152 : (1614202635 / 1000000000 : ℝ) ≤ Real.log (5023880510 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1023880510 / 9023880510 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1023880510 / 9023880510 : ℝ)) / (1 - (1023880510 / 9023880510 : ℝ)) =
    (5023880510 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt158 : Nat.primeCounting 929 = 158 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt162 : Nat.primeCounting 953 = 162 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper162 : (5087596346 / 1000000000 : ℝ) ≥ Real.log (162 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (34 / 290 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (34 / 290 : ℝ)) / (1 - (34 / 290 : ℝ)) =
    (162 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper162 : (1626805499 / 1000000000 : ℝ) ≥ Real.log (5087596346 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1087596346 / 9087596346 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1087596346 / 9087596346 : ℝ)) / (1 - (1087596346 / 9087596346 : ℝ)) =
    (5087596346 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower158 : (5062595023 / 1000000000 : ℝ) ≤ Real.log (158 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (30 / 286 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (30 / 286 : ℝ)) / (1 - (30 / 286 : ℝ)) =
    (158 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower158 : (1621879192 / 1000000000 : ℝ) ≤ Real.log (5062595023 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1062595023 / 9062595023 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1062595023 / 9062595023 : ℝ)) / (1 - (1062595023 / 9062595023 : ℝ)) =
    (5062595023 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt163 : Nat.primeCounting 967 = 163 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt168 : Nat.primeCounting 997 = 168 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper168 : (5123963990 / 1000000000 : ℝ) ≥ Real.log (168 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (40 / 296 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (40 / 296 : ℝ)) / (1 - (40 / 296 : ℝ)) =
    (168 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper168 : (1633928367 / 1000000000 : ℝ) ≥ Real.log (5123963990 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1123963990 / 9123963990 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1123963990 / 9123963990 : ℝ)) / (1 - (1123963990 / 9123963990 : ℝ)) =
    (5123963990 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower163 : (5093750190 / 1000000000 : ℝ) ≤ Real.log (163 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (35 / 291 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (35 / 291 : ℝ)) / (1 - (35 / 291 : ℝ)) =
    (163 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower163 : (1628014325 / 1000000000 : ℝ) ≤ Real.log (5093750190 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1093750190 / 9093750190 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1093750190 / 9093750190 : ℝ)) / (1 - (1093750190 / 9093750190 : ℝ)) =
    (5093750190 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt169 : Nat.primeCounting 1009 = 169 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt175 : Nat.primeCounting 1039 = 175 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper175 : (5164785984 / 1000000000 : ℝ) ≥ Real.log (175 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (47 / 303 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (47 / 303 : ℝ)) / (1 - (47 / 303 : ℝ)) =
    (175 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper175 : (1641863676 / 1000000000 : ℝ) ≥ Real.log (5164785984 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1164785984 / 9164785984 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1164785984 / 9164785984 : ℝ)) / (1 - (1164785984 / 9164785984 : ℝ)) =
    (5164785984 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower169 : (5129898704 / 1000000000 : ℝ) ≤ Real.log (169 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (41 / 297 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (41 / 297 : ℝ)) / (1 - (41 / 297 : ℝ)) =
    (169 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower169 : (1635085903 / 1000000000 : ℝ) ≤ Real.log (5129898704 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1129898704 / 9129898704 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1129898704 / 9129898704 : ℝ)) / (1 - (1129898704 / 9129898704 : ℝ)) =
    (5129898704 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt176 : Nat.primeCounting 1049 = 176 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt184 : Nat.primeCounting 1097 = 184 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper184 : (5214935768 / 1000000000 : ℝ) ≥ Real.log (184 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (56 / 312 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (56 / 312 : ℝ)) / (1 - (56 / 312 : ℝ)) =
    (184 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper184 : (1651526782 / 1000000000 : ℝ) ≥ Real.log (5214935768 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1214935768 / 9214935768 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1214935768 / 9214935768 : ℝ)) / (1 - (1214935768 / 9214935768 : ℝ)) =
    (5214935768 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower176 : (5170483985 / 1000000000 : ℝ) ≤ Real.log (176 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (48 / 304 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (48 / 304 : ℝ)) / (1 - (48 / 304 : ℝ)) =
    (176 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower176 : (1642966288 / 1000000000 : ℝ) ≤ Real.log (5170483985 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1170483985 / 9170483985 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1170483985 / 9170483985 : ℝ)) / (1 - (1170483985 / 9170483985 : ℝ)) =
    (5170483985 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt185 : Nat.primeCounting 1103 = 185 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt192 : Nat.primeCounting 1163 = 192 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper192 : (5257495383 / 1000000000 : ℝ) ≥ Real.log (192 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (64 / 320 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (64 / 320 : ℝ)) / (1 - (64 / 320 : ℝ)) =
    (192 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper192 : (1659654761 / 1000000000 : ℝ) ≥ Real.log (5257495383 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1257495383 / 9257495383 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1257495383 / 9257495383 : ℝ)) / (1 - (1257495383 / 9257495383 : ℝ)) =
    (5257495383 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower185 : (5220355815 / 1000000000 : ℝ) ≤ Real.log (185 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (57 / 313 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (57 / 313 : ℝ)) / (1 - (57 / 313 : ℝ)) =
    (185 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower185 : (1652565553 / 1000000000 : ℝ) ≤ Real.log (5220355815 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1220355815 / 9220355815 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1220355815 / 9220355815 : ℝ)) / (1 - (1220355815 / 9220355815 : ℝ)) =
    (5220355815 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

set_option maxRecDepth 4096 in
private theorem countAt193 : Nat.primeCounting 1171 = 193 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

set_option maxRecDepth 4096 in
private theorem countAt200 : Nat.primeCounting 1223 = 200 :=
  (FinitePrimeCount.count_correct (r := 36) (by decide)).trans rfl

private theorem logUpper200 : (5298317377 / 1000000000 : ℝ) ≥ Real.log (200 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (72 / 328 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (72 / 328 : ℝ)) / (1 - (72 / 328 : ℝ)) =
    (200 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem loglogUpper200 : (1667389305 / 1000000000 : ℝ) ≥ Real.log (5298317377 / 1000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1298317377 / 9298317377 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1298317377 / 9298317377 : ℝ)) / (1 - (1298317377 / 9298317377 : ℝ)) =
    (5298317377 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9]

private theorem logLower193 : (5262690178 / 1000000000 : ℝ) ≤ Real.log (193 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (65 / 321 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (65 / 321 : ℝ)) / (1 - (65 / 321 : ℝ)) =
    (193 : ℝ) / 2 ^ 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem loglogLower193 : (1660642326 / 1000000000 : ℝ) ≤ Real.log (5262690178 / 1000000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1262690178 / 9262690178 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (1262690178 / 9262690178 : ℝ)) / (1 - (1262690178 / 9262690178 : ℝ)) =
    (5262690178 / 1000000000 : ℝ) / 2 ^ 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

theorem target_bound : target_pred (1354954/1000000) := by
  intro n hn p _ hp hc
  rw [countIcc] at hc
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  by_cases hm : n ≤ 20
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt20 countAt20
      logLower20 loglogLower20 logUpper20 loglogUpper20
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 21
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt21 countAt21
      logLower21 loglogLower21 logUpper21 loglogUpper21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 22
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt22 countAt22
      logLower22 loglogLower22 logUpper22 loglogUpper22
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 23
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt23 countAt23
      logLower23 loglogLower23 logUpper23 loglogUpper23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 24
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt24 countAt24
      logLower24 loglogLower24 logUpper24 loglogUpper24
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 25
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt25 countAt25
      logLower25 loglogLower25 logUpper25 loglogUpper25
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 26
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt26 countAt26
      logLower26 loglogLower26 logUpper26 loglogUpper26
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 28
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt27 countAt28
      logLower27 loglogLower27 logUpper28 loglogUpper28
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 30
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt29 countAt30
      logLower29 loglogLower29 logUpper30 loglogUpper30
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 31
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt31 countAt31
      logLower31 loglogLower31 logUpper31 loglogUpper31
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 32
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt32 countAt32
      logLower32 loglogLower32 logUpper32 loglogUpper32
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 34
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt33 countAt34
      logLower33 loglogLower33 logUpper34 loglogUpper34
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 35
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt35 countAt35
      logLower35 loglogLower35 logUpper35 loglogUpper35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 36
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt36 countAt36
      logLower36 loglogLower36 logUpper36 loglogUpper36
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 37
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt37 countAt37
      logLower37 loglogLower37 logUpper37 loglogUpper37
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 39
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt38 countAt39
      logLower38 loglogLower38 logUpper39 loglogUpper39
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 40
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt40 countAt40
      logLower40 loglogLower40 logUpper40 loglogUpper40
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 42
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt41 countAt42
      logLower41 loglogLower41 logUpper42 loglogUpper42
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 44
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt43 countAt44
      logLower43 loglogLower43 logUpper44 loglogUpper44
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 46
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt45 countAt46
      logLower45 loglogLower45 logUpper46 loglogUpper46
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 47
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt47 countAt47
      logLower47 loglogLower47 logUpper47 loglogUpper47
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 48
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt48 countAt48
      logLower48 loglogLower48 logUpper48 loglogUpper48
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 50
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt49 countAt50
      logLower49 loglogLower49 logUpper50 loglogUpper50
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 53
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt51 countAt53
      logLower51 loglogLower51 logUpper53 loglogUpper53
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 55
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt54 countAt55
      logLower54 loglogLower54 logUpper55 loglogUpper55
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 58
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt56 countAt58
      logLower56 loglogLower56 logUpper58 loglogUpper58
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 61
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt59 countAt61
      logLower59 loglogLower59 logUpper61 loglogUpper61
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 63
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt62 countAt63
      logLower62 loglogLower62 logUpper63 loglogUpper63
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 66
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt64 countAt66
      logLower64 loglogLower64 logUpper66 loglogUpper66
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 68
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt67 countAt68
      logLower67 loglogLower67 logUpper68 loglogUpper68
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 71
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt69 countAt71
      logLower69 loglogLower69 logUpper71 loglogUpper71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 74
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt72 countAt74
      logLower72 loglogLower72 logUpper74 loglogUpper74
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 77
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt75 countAt77
      logLower75 loglogLower75 logUpper77 loglogUpper77
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 80
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt78 countAt80
      logLower78 loglogLower78 logUpper80 loglogUpper80
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 83
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt81 countAt83
      logLower81 loglogLower81 logUpper83 loglogUpper83
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 87
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt84 countAt87
      logLower84 loglogLower84 logUpper87 loglogUpper87
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 91
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt88 countAt91
      logLower88 loglogLower88 logUpper91 loglogUpper91
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 96
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt92 countAt96
      logLower92 loglogLower92 logUpper96 loglogUpper96
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 99
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt97 countAt99
      logLower97 loglogLower97 logUpper99 loglogUpper99
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 102
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt100 countAt102
      logLower100 loglogLower100 logUpper102 loglogUpper102
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 106
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt103 countAt106
      logLower103 loglogLower103 logUpper106 loglogUpper106
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 110
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt107 countAt110
      logLower107 loglogLower107 logUpper110 loglogUpper110
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 115
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt111 countAt115
      logLower111 loglogLower111 logUpper115 loglogUpper115
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 121
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt116 countAt121
      logLower116 loglogLower116 logUpper121 loglogUpper121
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 127
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt122 countAt127
      logLower122 loglogLower122 logUpper127 loglogUpper127
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 133
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt128 countAt133
      logLower128 loglogLower128 logUpper133 loglogUpper133
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 138
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt134 countAt138
      logLower134 loglogLower134 logUpper138 loglogUpper138
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 145
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt139 countAt145
      logLower139 loglogLower139 logUpper145 loglogUpper145
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 151
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt146 countAt151
      logLower146 loglogLower146 logUpper151 loglogUpper151
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 157
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt152 countAt157
      logLower152 loglogLower152 logUpper157 loglogUpper157
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 162
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt158 countAt162
      logLower158 loglogLower158 logUpper162 loglogUpper162
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 168
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt163 countAt168
      logLower163 loglogLower163 logUpper168 loglogUpper168
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 175
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt169 countAt175
      logLower169 loglogLower169 logUpper175 loglogUpper175
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 184
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt176 countAt184
      logLower176 loglogLower176 logUpper184 loglogUpper184
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases hm : n ≤ 192
  · exact fromBlock (by omega) hm (by norm_num) (by norm_num) hp hc countAt185 countAt192
      logLower185 loglogLower185 logUpper192 loglogUpper192
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact fromBlock (by omega) hhi (by norm_num) (by norm_num) hp hc countAt193 countAt200
      logLower193 loglogLower193 logUpper200 loglogUpper200
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
