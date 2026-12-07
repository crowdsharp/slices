/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b39-robin-ratio-post5040-window-10000-upper/ (or sharded slices/ro/b39-robin-ratio-post5040-window-10000-upper/; exclude .lake/) -/

import Mathlib

namespace SharpBounds

/-- Post-5040 Robin Ratio Ceiling max_{5041≤n≤10000} σ(n) / (n log log n) ≤ C (`max_{5041 <= n <= 10000} sigma(n) / (n * log(log n)) <= C  (1.739917... at n = 7560 < e^gamma = 1.781072...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 5041 ≤ n ∧ n ≤ 10000 → ((((Finset.Icc 1 n).filter (fun d => d ∣ n)).sum id : ℕ) : ℝ) ≤ C * ((n : ℝ) * Real.log (Real.log (n : ℝ)))

end SharpBounds
/-
Copyright (c) 2026 Jonas Whidden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Whidden
-/



/-!
# Rational certificates for logarithms

This file gives exact rational lower and upper bounds for the real logarithm
using finite truncations of the atanh series.
-/



namespace Rat

/-- The first `N` terms of the atanh-series lower bound for `log q`. -/
def logSeriesLower (q : Rat) (N : Nat) : Rat :=
  2 * Finset.sum (Finset.range N)
    (fun i => ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : Nat))

/-- The atanh-series lower bound plus a geometric majorant for its tail. -/
def logSeriesUpper (q : Rat) (N : Nat) : Rat :=
  logSeriesLower q N +
    2 * ((q - 1) / (q + 1)) ^ (2 * N + 1) /
      (1 - ((q - 1) / (q + 1)) ^ 2)

/-- The rational lower certificate is at most the real logarithm. -/
theorem logSeriesLower_le_log {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    (logSeriesLower q N : Real) ≤ Real.log (q : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.sum_range_le_log_div hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesLower
  push_cast
  linarith

/-- The real logarithm is at most the rational upper certificate. -/
theorem log_le_logSeriesUpper {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    Real.log (q : Real) ≤ (logSeriesUpper q N : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesUpper logSeriesLower
  push_cast
  rw [mul_div_assoc]
  linarith

end Rat
namespace SharpBounds
open Real
private theorem log_of_scaled (q : ℚ) (k t : ℕ) (lo hi : ℚ) (hq : 1 ≤ q)
    (hl : lo ≤ k * (693147180/10^9 : ℚ) + Rat.logSeriesLower q t)
    (hu : k * (693147181/10^9 : ℚ) + Rat.logSeriesUpper q t ≤ hi) :
    (lo : ℝ) ≤ log ((2:ℝ)^k * q) ∧ log ((2:ℝ)^k * q) ≤ hi := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hq)
  rw [log_mul (by positivity) hpos.ne', log_pow]
  have hlo := (Rat.cast_le (K := ℝ)).2 hl
  have hhi := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hlo hhi
  constructor
  · apply hlo.trans
    apply add_le_add _ (Rat.logSeriesLower_le_log hq t)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [log_two_gt_d9]
  · apply le_trans _ hhi
    apply add_le_add _ (Rat.log_le_logSeriesUpper hq t)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [log_two_lt_d9]

private theorem locked_divs (n : ℕ) :
    ((Finset.Icc 1 n).filter (fun d => d ∣ n)) = n.divisors := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hk, hn⟩, hd⟩
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, hn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hd⟩
/- The proof uses the tangent to log(log L) at L = log n. The tangent
   method is also developed in kimihiro64/Robin1984 (CAProfile and
   RobinTangentTransfer). The finite cutoff and the integer comparisons
   below use only Mathlib and are checked in this file. -/
open Filter Real Finset
open scoped Topology

private def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Trial division with structural fuel gives a kernel-reducible smallest factor. -/
private def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, k => if n < k*k then n else if n % k = 0 then k else trial n f (k+2)

private theorem trial_eq (n f k : ℕ) (h : n < (k + 2*f)^2) :
    trial n f k = Nat.minFacAux n k := by
  induction f generalizing k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_two] at h
    rw [trial, Nat.minFacAux, ite_eq_left h]
  | succ f ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · rfl
    · apply ih
      convert h using 2; ring

/-- Product of the primes through 362, a trial-division bound for this certificate. -/
private def smallPrimes : ℕ := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990

private theorem small_prime_dvd : ∀ i : Fin 363, i.val.Prime → i.val ∣ smallPrimes := by
  decide +kernel

private theorem prime_of_gcd {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 131072)
    (hc : n.gcd smallPrimes = 1) : n.Prime := by
  by_contra h
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) h
  have hlt : n.minFac < 363 := by
    by_contra! hge
    have := Nat.pow_le_pow_left hge 2
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (small_prime_dvd ⟨_,hlt⟩ hp)
  rw [hc] at hd
  exact hp.not_dvd_one hd

private def firstFactor (n : ℕ) :=
  if n % 2 = 0 then 2 else
  if n ≤ 131072 ∧ n.gcd smallPrimes = 1 then n else trial n (if n ≤ 131072 then 192 else n) 3

private theorem firstFactor_eq (n : ℕ) : firstFactor n = n.minFac := by
  rw [firstFactor, Nat.minFac_eq]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
  · rename_i hodd
    split
    · rename_i h
      have hn : n ≠ 0 := by intro e; simp [e] at hodd
      by_cases h1 : n = 1
      · simp [h1, Nat.minFacAux]
      · have pr := prime_of_gcd (by omega) h.1 h.2
        simpa only [Nat.minFac_eq, Nat.dvd_iff_mod_eq_zero, ite_eq_right hodd] using pr.minFac_eq.symm
    · apply trial_eq
      split <;> rename_i hb
      · norm_num; omega
      · nlinarith [Nat.zero_le (n*n)]

private def factors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n =>
    if n < 2 then [] else
      let p := firstFactor n
      p :: factors f (n / p)

private theorem factors_eq (f n : ℕ) (h : n < 2 ^ f) : factors f n = n.primeFactorsList := by
  induction f generalizing n with
  | zero => have : n = 0 := by simpa using h
            simp [this, factors]
  | succ f ih =>
    rcases n with _ | _ | n
    · simp [factors]
    · simp [factors]
    · rw [factors, ite_eq_right (by omega), firstFactor_eq, Nat.primeFactorsList]
      apply congrArg (_ :: ·)
      apply ih
      apply (Nat.div_lt_iff_lt_mul (Nat.minFac_pos _)).2
      rw [pow_succ] at h
      exact h.trans_le (Nat.mul_le_mul_left _ (Nat.minFac_prime (by omega : n+2 ≠ 1)).two_le)

private def fastSigma (n : ℕ) : ℕ :=
  let ps := factors (if n ≤ 131072 then 18 else n+1) n
  ∏ p ∈ ps.toFinset, ∑ k ∈ Finset.range (ps.count p + 1), p ^ k

private theorem fastSigma_eq {n : ℕ} (hn : 0 < n) : fastSigma n = sigma n := by
  have h : n < 2 ^ (if n ≤ 131072 then 18 else n+1) := by
    split
    · norm_num; omega
    · exact (Nat.lt_two_pow_self ..).trans_le (by simp [pow_succ])
  simp only [fastSigma, factors_eq _ n h, Nat.primeFactorsList_count_eq,
    sigma, Nat.sum_divisors hn.ne', Nat.primeFactors]

private def checkRun (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, lo => p lo && checkRun p len (lo+1)

private theorem checkRun_sound {p : ℕ → Bool} {len lo n : ℕ}
    (h : checkRun p len lo = true) (hl : lo ≤ n) (hu : n < lo+len) : p n = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : n = lo
    · simpa [he] using h₁
    · exact ih h₂ (by omega) (by omega)


private def checkAbundance (n : ℕ) : Bool :=
  if n < 7560 then decide (100 * fastSigma n ≤ 370 * n)
  else decide (21 * fastSigma n ≤ 80 * n)
private def allBlocks : ℕ → ℕ → Prop
  | 0, b => checkRun checkAbundance 78 (5041 + 78*b) = true
  | d+1, b => allBlocks d b ∧ allBlocks d (b + 2^d)
private theorem blocks_sound {d b j : ℕ} (h : allBlocks d b)
    (hl : b ≤ j) (hu : j < b+2^d) :
    checkRun checkAbundance 78 (5041+78*j) = true := by
  induction d generalizing b with
  | zero =>
    have e : j = b := by simp at hu; omega
    simpa only [e, allBlocks] using h
  | succ d ih =>
    obtain ⟨ha,hb⟩ := h
    rw [pow_succ] at hu
    by_cases hmid : j < b+2^d
    · exact ih ha hl hmid
    · exact ih hb (by omega) (by omega)
set_option maxHeartbeats 0 in
private theorem all_checked : allBlocks 6 0 := by
  iterate 6 (all_goals apply And.intro)
  all_goals change checkRun checkAbundance 78 _ = true
  all_goals decide +kernel
private theorem checked {n : ℕ} (h : 5041 ≤ n) (hh : n ≤ 10000) : checkAbundance n = true := by
  let j := (n-5041)/78
  have hu : j < 64 := by dsimp [j]; omega
  apply checkRun_sound (blocks_sound (j:=j) all_checked (Nat.zero_le j) (by simpa using hu)) <;> dsimp [j] <;> omega
private theorem log5041 : ((21313399/2500000) : ℝ) ≤ log 5041 ∧ log 5041 ≤ (85253599/10000000) := by
  convert log_of_scaled (5041/4096) 12 14 (21313399/2500000) (85253599/10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem loglog5041 : ((21430451/10000000) : ℝ) ≤ log (21313399/2500000) ∧ log (21313399/2500000) ≤ (10715227/5000000) := by
  convert log_of_scaled (21313399/20000000) 3 14 (21430451/10000000) (10715227/5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

private theorem floor5041 {n : ℕ} (hn : 5041 ≤ n) :
    (370/100:ℝ) ≤ (1739917/1000000) * log (log (n:ℝ)) := by
  have h1 := log5041.1.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (5041:ℝ) ≤ n))
  have h2 := loglog5041.1.trans (log_le_log (by norm_num) h1)
  linarith only [h2]
private theorem log7560 : ((89306263/10000000) : ℝ) ≤ log 7560 ∧ log 7560 ≤ (44653133/5000000) := by
  convert log_of_scaled (945/512) 12 14 (89306263/10000000) (44653133/5000000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem loglog7560 : ((1368429/625000) : ℝ) ≤ log (89306263/10000000) ∧ log (89306263/10000000) ≤ (21894867/10000000) := by
  convert log_of_scaled (89306263/80000000) 3 14 (1368429/625000) (21894867/10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

private theorem floor7560 {n : ℕ} (hn : 7560 ≤ n) :
    (80/21:ℝ) ≤ (1739917/1000000) * log (log (n:ℝ)) := by
  have h1 := log7560.1.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (7560:ℝ) ≤ n))
  have h2 := loglog7560.1.trans (log_le_log (by norm_num) h1)
  linarith only [h2]

theorem target_bound : target_pred (1739917/1000000) := by
  rintro n ⟨hl,hu⟩
  simp only [locked_divs, id_eq]
  have hc := checked hl hu
  have hn : 0 < n := by omega
  by_cases hb : n < 7560
  · have ha : 100 * sigma n ≤ 370*n := by
      simpa only [checkAbundance, if_pos hb, fastSigma_eq hn, decide_eq_true_eq] using hc
    have ha' : 100 * (sigma n:ℝ) ≤ 370*n := by exact_mod_cast ha
    have h := mul_le_mul_of_nonneg_right (floor5041 hl) (Nat.cast_nonneg (α:=ℝ) n)
    change (sigma n:ℝ) ≤ _
    linarith only [h,ha']
  · have ha : 21 * sigma n ≤ 80*n := by
      simpa only [checkAbundance, if_neg hb, fastSigma_eq hn, decide_eq_true_eq] using hc
    have ha' : 21 * (sigma n:ℝ) ≤ 80*n := by exact_mod_cast ha
    have h := mul_le_mul_of_nonneg_right (floor7560 (by omega : 7560 ≤ n)) (Nat.cast_nonneg (α:=ℝ) n)
    change (sigma n:ℝ) ≤ _
    linarith only [h,ha']
end SharpBounds
#print axioms SharpBounds.target_bound
