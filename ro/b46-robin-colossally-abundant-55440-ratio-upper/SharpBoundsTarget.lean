/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b46-robin-colossally-abundant-55440-ratio-upper/ (or sharded slices/ro/b46-robin-colossally-abundant-55440-ratio-upper/; exclude .lake/) -/

import Mathlib

namespace SharpBounds

/-- Robin Normalized Abundancy Ratio σ(55440) / (55440 · log log 55440) ≤ C (First Colossally Abundant Past 5040) (`sigma(55440) / (55440 * log(log 55440)) <= C  (9/5 -> sharp 1.7512465... < e^gamma)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ u : ℝ, u = (((Nat.divisors 55440).sum id : ℕ) : ℝ) / (55440 * Real.log (Real.log 55440)) → u ≤ C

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
private theorem log55440 : ((21846113/2000000) : ℝ) ≤ log 55440 ∧ log 55440 ≤ (13653821/1250000) := by
  convert log_of_scaled (3465/2048) 15 14 (21846113/2000000) (13653821/1250000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem loglog55440 : ((23908757/10000000) : ℝ) ≤ log (21846113/2000000) ∧ log (21846113/2000000) ≤ (597719/250000) := by
  convert log_of_scaled (21846113/16000000) 3 14 (23908757/10000000) (597719/250000) (by decide +kernel) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

/- Reuse the Stage 2 Robin-window divisor-sum checker and scaled logarithm bounds. -/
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


theorem target_bound : target_pred (1751247/1000000) := by
  rintro u rfl
  have hd : sigma 55440 = 232128 := by
    rw [← fastSigma_eq (by decide : 0 < 55440)]
    decide +kernel
  change (sigma 55440 : ℝ) / (55440 * log (log 55440)) ≤ _
  rw [hd]
  have h := loglog55440.1.trans (log_le_log (by norm_num) log55440.1)
  apply (div_le_iff₀ (mul_pos (by norm_num) (by linarith only [h]))).2
  norm_num only [Nat.cast_ofNat]
  linarith only [h]
end SharpBounds
#print axioms SharpBounds.target_bound
