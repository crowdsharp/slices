import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Prime

/- @donor: bounded-prime-gap-witness-search | Checks a bounded interval for a certified prime and transfers the witness to a consecutive-prime gap. -/
namespace FinitePrimeGap

def trialPrime (r p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < r * r) &&
    (List.range (min r p)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem trialPrime_sound {r p : ℕ} (h : trialPrime r p = true) : Nat.Prime p := by
  obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hmin, hmax⟩ := of_decide_eq_true hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hmin, ?_⟩
  intro d hd₂ hdp hdiv
  have hsmall : d < min r p := lt_min
    (lt_of_le_of_lt hdp (Nat.sqrt_lt.mpr hmax))
    (lt_of_le_of_lt hdp (Nat.sqrt_lt_self (by omega)))
  have ht := List.all_eq_true.mp hd d (List.mem_range.mpr hsmall)
  rcases of_decide_eq_true ht with hsmall | hmod
  · exact (Nat.not_lt_of_ge hd₂) hsmall
  · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)

def search (r p width : ℕ) : Bool :=
  (List.range' (p + 1) width).any (trialPrime r)

theorem gap_le_of_search {r p q width : ℕ} (h : search r p width = true)
    (hgap : ∀ t : ℕ, p < t → t < q → ¬ Nat.Prime t) : q - p ≤ width := by
  obtain ⟨t, ht, hprime⟩ := List.any_eq_true.mp h
  obtain ⟨hlo, hhi⟩ := List.mem_range'_1.mp ht
  have hq : q ≤ t := le_of_not_gt fun hlt =>
    hgap t (by omega) hlt (trialPrime_sound hprime)
  omega

theorem for_every_start {lo hi : ℕ} {f : ℕ → Bool}
    (hcheck : (List.range' lo (hi + 1 - lo)).all f = true)
    {p : ℕ} (hlo : lo ≤ p) (hhi : p ≤ hi) : f p = true :=
  List.all_eq_true.mp hcheck p (List.mem_range'_1.mpr ⟨hlo, by omega⟩)

example : 127 - 113 ≤ 14 :=
  gap_le_of_search (r := 16) (p := 113) (q := 127) rfl (by
    intro t hlo hhi
    interval_cases t <;> norm_num)

end FinitePrimeGap
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cr/b36-cramer-normalized-gap-p11-to-1000-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Cramér Normalized Prime-Gap Upper Bound max_{11≤p<q≤1000} (q − p) / (log p)² ≤ C (`max_{11 <= p < q <= 1000 consecutive primes} (q - p) / (log p)^2 <= C  (14 / (log 113)^2 = 0.626449...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, 11 ≤ p ∧ p < q ∧ q ≤ 1000 ∧ Nat.Prime p ∧ Nat.Prime q ∧ (∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) → ((q : ℝ) - (p : ℝ)) ≤ C * (Real.log (p : ℝ)) ^ 2

private def gapWidth (p : ℕ) : ℕ :=
  if p < 13 then 2 else if p < 23 then 4 else if p < 89 then 6 else if p < 113 then 8 else if p < 523 then 14 else if p < 887 then 18 else 20

set_option maxRecDepth 4096 in
private theorem searchAt11 :
    (List.range' 11 (75 + 1 - 11)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt76 :
    (List.range' 76 (140 + 1 - 76)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt141 :
    (List.range' 141 (205 + 1 - 141)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt206 :
    (List.range' 206 (270 + 1 - 206)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt271 :
    (List.range' 271 (335 + 1 - 271)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt336 :
    (List.range' 336 (400 + 1 - 336)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt401 :
    (List.range' 401 (465 + 1 - 401)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt466 :
    (List.range' 466 (530 + 1 - 466)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt531 :
    (List.range' 531 (595 + 1 - 531)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt596 :
    (List.range' 596 (660 + 1 - 596)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt661 :
    (List.range' 661 (725 + 1 - 661)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt726 :
    (List.range' 726 (790 + 1 - 726)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt791 :
    (List.range' 791 (855 + 1 - 791)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt856 :
    (List.range' 856 (920 + 1 - 856)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt921 :
    (List.range' 921 (985 + 1 - 921)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt986 :
    (List.range' 986 (1000 + 1 - 986)).all (fun p => FinitePrimeGap.search 32 p (gapWidth p)) = true := rfl

private theorem allStarts (p : ℕ) (hlo : 11 ≤ p) (hhi : p ≤ 1000) :
    FinitePrimeGap.search 32 p (gapWidth p) = true := by
  by_cases h75 : p ≤ 75
  · exact FinitePrimeGap.for_every_start searchAt11 (by omega) h75
  by_cases h140 : p ≤ 140
  · exact FinitePrimeGap.for_every_start searchAt76 (by omega) h140
  by_cases h205 : p ≤ 205
  · exact FinitePrimeGap.for_every_start searchAt141 (by omega) h205
  by_cases h270 : p ≤ 270
  · exact FinitePrimeGap.for_every_start searchAt206 (by omega) h270
  by_cases h335 : p ≤ 335
  · exact FinitePrimeGap.for_every_start searchAt271 (by omega) h335
  by_cases h400 : p ≤ 400
  · exact FinitePrimeGap.for_every_start searchAt336 (by omega) h400
  by_cases h465 : p ≤ 465
  · exact FinitePrimeGap.for_every_start searchAt401 (by omega) h465
  by_cases h530 : p ≤ 530
  · exact FinitePrimeGap.for_every_start searchAt466 (by omega) h530
  by_cases h595 : p ≤ 595
  · exact FinitePrimeGap.for_every_start searchAt531 (by omega) h595
  by_cases h660 : p ≤ 660
  · exact FinitePrimeGap.for_every_start searchAt596 (by omega) h660
  by_cases h725 : p ≤ 725
  · exact FinitePrimeGap.for_every_start searchAt661 (by omega) h725
  by_cases h790 : p ≤ 790
  · exact FinitePrimeGap.for_every_start searchAt726 (by omega) h790
  by_cases h855 : p ≤ 855
  · exact FinitePrimeGap.for_every_start searchAt791 (by omega) h855
  by_cases h920 : p ≤ 920
  · exact FinitePrimeGap.for_every_start searchAt856 (by omega) h920
  by_cases h985 : p ≤ 985
  · exact FinitePrimeGap.for_every_start searchAt921 (by omega) h985
  exact FinitePrimeGap.for_every_start searchAt986 (by omega) hhi
private theorem logLower11 : (2397895267 / 1000000000 : ℝ) ≤ Real.log 11 := by
  have h := Real.sum_range_le_log_div (x := (3 / 19 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (3 / 19 : ℝ)) / (1 - (3 / 19 : ℝ)) = (11 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem logLower13 : (2564949352 / 1000000000 : ℝ) ≤ Real.log 13 := by
  have h := Real.sum_range_le_log_div (x := (5 / 21 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (5 / 21 : ℝ)) / (1 - (5 / 21 : ℝ)) = (13 : ℝ) / 2 ^ 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem logLower23 : (3135494210 / 1000000000 : ℝ) ≤ Real.log 23 := by
  have h := Real.sum_range_le_log_div (x := (7 / 39 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (7 / 39 : ℝ)) / (1 - (7 / 39 : ℝ)) = (23 : ℝ) / 2 ^ 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem logLower89 : (4488636364 / 1000000000 : ℝ) ≤ Real.log 89 := by
  have h := Real.sum_range_le_log_div (x := (25 / 153 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (25 / 153 : ℝ)) / (1 - (25 / 153 : ℝ)) = (89 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem logLower113 : (4727387813 / 1000000000 : ℝ) ≤ Real.log 113 := by
  have h := Real.sum_range_le_log_div (x := (49 / 177 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (49 / 177 : ℝ)) / (1 - (49 / 177 : ℝ)) = (113 : ℝ) / 2 ^ 6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem logLower523 : (6259581459 / 1000000000 : ℝ) ≤ Real.log 523 := by
  have h := Real.sum_range_le_log_div (x := (11 / 1035 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (11 / 1035 : ℝ)) / (1 - (11 / 1035 : ℝ)) = (523 : ℝ) / 2 ^ 9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem logLower887 : (6787844977 / 1000000000 : ℝ) ≤ Real.log 887 := by
  have h := Real.sum_range_le_log_div (x := (375 / 1399 : ℝ)) (by norm_num) (by norm_num) 10
  rw [show (1 + (375 / 1399 : ℝ)) / (1 - (375 / 1399 : ℝ)) = (887 : ℝ) / 2 ^ 9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_gt_d9]

private theorem scaledLower {p a w : ℕ} {l : ℝ} (ha : a ≤ p) (ha0 : 0 < (a : ℝ))
    (hl : l ≤ Real.log a) (hl0 : 0 ≤ l)
    (hw : (w : ℝ) ≤ (62644879 / 100000000 : ℝ) * l ^ 2) :
    (w : ℝ) ≤ (62644879 / 100000000 : ℝ) * (Real.log p) ^ 2 := by
  have hp : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast ha
  exact hw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl0 (hl.trans (Real.log_le_log ha0 hp)) _) (by norm_num))

private theorem widthBound (p : ℕ) (hp : 11 ≤ p) :
    (gapWidth p : ℝ) ≤ (62644879 / 100000000 : ℝ) * (Real.log p) ^ 2 := by
  by_cases h13 : p < 13
  · rw [gapWidth, if_pos h13]
    exact scaledLower (w := 2) (by omega : 11 ≤ p) (by norm_num) logLower11 (by norm_num) (by norm_num)
  by_cases h23 : p < 23
  · rw [gapWidth, if_neg h13, if_pos h23]
    exact scaledLower (w := 4) (by omega : 13 ≤ p) (by norm_num) logLower13 (by norm_num) (by norm_num)
  by_cases h89 : p < 89
  · rw [gapWidth, if_neg h13, if_neg h23, if_pos h89]
    exact scaledLower (w := 6) (by omega : 23 ≤ p) (by norm_num) logLower23 (by norm_num) (by norm_num)
  by_cases h113 : p < 113
  · rw [gapWidth, if_neg h13, if_neg h23, if_neg h89, if_pos h113]
    exact scaledLower (w := 8) (by omega : 89 ≤ p) (by norm_num) logLower89 (by norm_num) (by norm_num)
  by_cases h523 : p < 523
  · rw [gapWidth, if_neg h13, if_neg h23, if_neg h89, if_neg h113, if_pos h523]
    exact scaledLower (w := 14) (by omega : 113 ≤ p) (by norm_num) logLower113 (by norm_num) (by norm_num)
  by_cases h887 : p < 887
  · rw [gapWidth, if_neg h13, if_neg h23, if_neg h89, if_neg h113, if_neg h523, if_pos h887]
    exact scaledLower (w := 18) (by omega : 523 ≤ p) (by norm_num) logLower523 (by norm_num) (by norm_num)
  rw [gapWidth, if_neg h13, if_neg h23, if_neg h89, if_neg h113, if_neg h523, if_neg h887]
  exact scaledLower (w := 20) (by omega : 887 ≤ p) (by norm_num) logLower887 (by norm_num) (by norm_num)

theorem target_bound : target_pred (62644879/100000000) := by
  intro p q ⟨hp, hpq, hq, _, _, hnone⟩
  have hsearch := allStarts p hp (by omega)
  have hgap := FinitePrimeGap.gap_le_of_search (q := q) hsearch (fun t hpt htq => hnone t ⟨hpt, htq⟩)
  have hgapReal : (q : ℝ) - (p : ℝ) ≤ (gapWidth p : ℝ) := by
    rw [← Nat.cast_sub hpq.le]
    exact_mod_cast hgap
  exact hgapReal.trans (widthBound p hp)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
