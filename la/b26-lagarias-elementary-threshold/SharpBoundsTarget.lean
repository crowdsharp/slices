import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option maxRecDepth 12000

namespace SharpBounds

def target_pred (N : ℝ) : Prop :=
  1 ≤ N ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ N →
    let Hn : ℝ := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)
    ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ Hn + Real.exp Hn * Real.log Hn

end SharpBounds

/- Stage 2 verified prefix through 512 (records 2257 and 2258). -/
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


end Rat
namespace SharpBounds
open Real Finset
private def expPoly (q : ℚ) (t : ℕ) : ℚ :=
  ∑ i ∈ range t, q^i / (Nat.factorial i : ℚ)

private theorem rhs_lower (q : ℚ) (t u : ℕ) {n : ℕ}
    (h1 : 1 ≤ q) (hH : q ≤ harmonic n)
    (hL : 0 ≤ Rat.logSeriesLower q u) :
    ((q + expPoly q t * Rat.logSeriesLower q u : ℚ) : ℝ) ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast h1
  have hh : (q : ℝ) ≤ harmonic n := by exact_mod_cast hH
  have he : (expPoly q t : ℝ) ≤ exp (q : ℝ) := by
    unfold expPoly
    push_cast
    exact sum_le_exp_of_nonneg (by linarith) _
  have hl := (Rat.logSeriesLower_le_log h1 u).trans (log_le_log (by linarith) hh)
  push_cast
  apply add_le_add hh
  exact mul_le_mul (he.trans (exp_le_exp.mpr hh)) hl (by exact_mod_cast hL) (exp_pos _).le

private theorem harmonic_mono' : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

private theorem harmonic_rewrite (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ = (harmonic n : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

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

private def firstFactor (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else trial n (if n ≤ 1048576 then 512 else n) 3

private theorem firstFactor_eq (n : ℕ) : firstFactor n = n.minFac := by
  rw [firstFactor, Nat.minFac_eq]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
  · apply trial_eq
    split
    · norm_num; omega
    · nlinarith only [Nat.zero_le (n*n)]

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
  if n = 0 then 0 else
    let ps := factors (if n ≤ 1048576 then 21 else n+1) n
    ∏ p ∈ ps.toFinset, ∑ k ∈ Finset.range (ps.count p + 1), p ^ k

private theorem fastSigma_eq (n : ℕ) : fastSigma n = sigma n := by
  by_cases hz : n = 0
  · simp [hz, fastSigma, sigma]
  rw [fastSigma, if_neg hz]
  have h : n < 2 ^ (if n ≤ 1048576 then 21 else n+1) := by
    split
    · norm_num; omega
    · exact (Nat.lt_two_pow_self ..).trans_le (by simp [pow_succ])
  simp only [factors_eq _ n h, Nat.primeFactorsList_count_eq,
    sigma, Nat.sum_divisors hz, Nat.primeFactors]

private def NatCheck (a b c : ℕ) (n : ℕ) : Bool :=
  decide (a * fastSigma n + b * n ≤ c)
private def runCheck (a b c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, lo => NatCheck a b c lo && runCheck a b c len (lo+1)

private theorem runCheck_sound {a b c len lo n : ℕ}
    (h : runCheck a b c len lo = true) (hl : lo ≤ n) (hu : n < lo + len) :
    a * (∑ d ∈ n.divisors, d) + b * n ≤ c := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : n = lo
    · subst n
      simpa only [NatCheck, decide_eq_true_eq, fastSigma_eq, sigma] using ha
    · exact ih hb (by omega) (by omega)

private theorem block_lower (lo len a b c scale t u : ℕ) (q : ℚ)
    (hs : 0 < scale) (hq : 1 ≤ q) (hh : q ≤ harmonic lo)
    (hL : 0 ≤ Rat.logSeriesLower q u)
    (hc : (c : ℚ) / scale ≤ q + expPoly q t * Rat.logSeriesLower q u)
    (hr : runCheck a b c len lo = true) {n : ℕ} (hl : lo ≤ n) (hu : n < lo+len) :
    (a * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + b * (n : ℝ)) / scale ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  have hi := runCheck_sound hr hl hu
  have hi' : (a : ℝ) * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + b * (n : ℝ) ≤ c := by
    exact_mod_cast hi
  have hm := rhs_lower q t u hq (hh.trans (harmonic_mono' hl)) hL
  have hc' := (Rat.cast_le (K := ℝ)).2 hc
  push_cast at hc' hm
  exact (div_le_div_of_nonneg_right hi' (by positivity)).trans (hc'.trans hm)

private theorem prefix256 {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 256) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  by_cases h0 : n < 2
  · exact block_lower 1 1 1 0 1 1 18 12 (1/1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h1 : n < 3
  · exact block_lower 2 1 1 0 3 1 18 12 (3/2) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h2 : n < 4
  · exact block_lower 3 1 1 0 5 1 18 12 (18333/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h3 : n < 6
  · exact block_lower 4 2 1 0 7 1 18 12 (20833/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h4 : n < 8
  · exact block_lower 6 2 1 0 12 1 18 12 (24499/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h5 : n < 10
  · exact block_lower 8 2 1 0 17 1 18 12 (13589/5000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h6 : n < 12
  · exact block_lower 10 2 1 0 23 1 18 12 (29289/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h7 : n < 16
  · exact block_lower 12 4 1 0 28 1 24 22 (1551605339/500000000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h8 : n < 20
  · exact block_lower 16 4 1 0 39 1 18 12 (33807/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h9 : n < 24
  · exact block_lower 20 4 1 0 50 1 18 12 (35977/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h10 : n < 30
  · exact block_lower 24 6 1 0 61 1 18 12 (37759/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h11 : n < 36
  · exact block_lower 30 6 1 0 79 1 18 12 (39949/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h12 : n < 48
  · exact block_lower 36 12 1 0 97 1 18 12 (8349/2000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h13 : n < 60
  · exact block_lower 48 12 1 0 133 1 18 12 (44587/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h14 : n < 72
  · exact block_lower 60 12 1 0 170 1 18 12 (23399/5000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h15 : n < 84
  · exact block_lower 72 12 1 0 209 1 18 12 (3038/625) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h16 : n < 96
  · exact block_lower 84 12 1 0 247 1 18 12 (50139/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h17 : n < 120
  · exact block_lower 96 24 1 0 286 1 18 12 (51467/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h18 : n < 144
  · exact block_lower 120 24 1 0 366 1 18 12 (6711/1250) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h19 : n < 168
  · exact block_lower 144 24 1 0 446 1 18 12 (3469/625) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h20 : n < 180
  · exact block_lower 168 12 1 0 528 1 18 12 (57041/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h21 : n < 210
  · exact block_lower 180 30 1 0 569 1 18 12 (57729/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h22 : n < 240
  · exact block_lower 210 30 1 0 673 1 18 12 (59267/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact block_lower 240 17 1 0 777 1 18 12 (60599/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)


private theorem extension512 {n : ℕ} (hn : 257 ≤ n) (hu : n ≤ 512) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  by_cases h0 : n < 300
  · exact block_lower 257 43 1 0 837 1 18 12 (30641/5000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h1 : n < 336
  · exact block_lower 300 36 1 0 989 1 18 12 (31413/5000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h2 : n < 360
  · exact block_lower 336 24 1 0 1118 1 18 12 (31979/5000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h3 : n < 420
  · exact block_lower 360 60 1 0 1204 1 18 12 (64647/10000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h4 : n < 480
  · exact block_lower 420 60 1 0 1421 1 18 12 (33093/5000) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact block_lower 480 33 1 0 1640 1 18 12 (844/125) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)


/- Integer factorization and smooth-number screening adapted from @crazychao,
   CrowdSharp record 2254. The band comparisons below certify Lagarias directly. -/
/- The proof uses the tangent to log(log L) at L = log n. The tangent
   method is also developed in kimihiro64/Robin1984 (CAProfile and
   RobinTangentTransfer). The finite cutoff and the integer comparisons
   below use only Mathlib and are checked in this file. -/
open Filter Real Finset
open scoped Topology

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


private def band (n : ℕ) :=
  if n < 513 then 10000 else
  if n < 840 then 3374 else
  if n < 1680 then 3497 else
  if n < 2520 then 3657 else
  if n < 5040 then 3744 else
  if n < 10080 then 3884 else
  if n < 27720 then 4013 else
  if n < 55440 then 4186 else
  if n < 262144 then 4296 else
  if n < 655360 then 4460 else
  4600
private def testValue (n : ℕ) : Bool := decide (1000 * fastSigma n < band n * n)
/-- Each prime below 53 occurs to its largest power at most 1048576. -/
private def smoothCap : ℕ := 614606791916964222343651637489338810743638944653109088125062523447663411200000000

private def screen (n : ℕ) : Bool :=
  if n ≤ 5040 ∨ smoothCap % n = 0 then testValue n else true

private def testBlock (b : ℕ) := checkRun screen 256 (256*b+1)

/-- Each leaf verifies 256 consecutive integers. Splitting the tree keeps each
    individual kernel reduction small. -/
private def blockTree : ℕ → ℕ → Prop
  | 0, b => testBlock b = true
  | d+1, b => blockTree d b ∧ blockTree d (b + 2^d)

private theorem blockTree_sound {d b j : ℕ} (h : blockTree d b)
    (hl : b ≤ j) (hu : j < b + 2^d) : testBlock j = true := by
  induction d generalizing b with
  | zero =>
    have : j = b := by simp at hu; omega
    simpa only [this, blockTree] using h
  | succ d ih =>
    obtain ⟨h₁, h₂⟩ := h
    rw [pow_succ] at hu
    by_cases hmid : j < b + 2^d
    · exact ih h₁ hl hmid
    · exact ih h₂ (by omega) (by omega)

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate0 : blockTree 7 0 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate1 : blockTree 7 128 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate2 : blockTree 7 256 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate3 : blockTree 7 384 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate4 : blockTree 7 512 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate5 : blockTree 7 640 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate6 : blockTree 7 768 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate7 : blockTree 7 896 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate8 : blockTree 7 1024 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate9 : blockTree 7 1152 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate10 : blockTree 7 1280 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate11 : blockTree 7 1408 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate12 : blockTree 7 1536 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate13 : blockTree 7 1664 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate14 : blockTree 7 1792 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate15 : blockTree 7 1920 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate16 : blockTree 7 2048 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate17 : blockTree 7 2176 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate18 : blockTree 7 2304 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate19 : blockTree 7 2432 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate20 : blockTree 7 2560 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate21 : blockTree 7 2688 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate22 : blockTree 7 2816 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate23 : blockTree 7 2944 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate24 : blockTree 7 3072 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate25 : blockTree 7 3200 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate26 : blockTree 7 3328 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate27 : blockTree 7 3456 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate28 : blockTree 7 3584 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate29 : blockTree 7 3712 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate30 : blockTree 7 3840 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
private theorem finiteCertificate31 : blockTree 7 3968 := by
  iterate 7 (all_goals apply And.intro)
  all_goals change testBlock _ = true
  all_goals decide +kernel

private theorem finite_certificate : ∀ i : Fin 32, blockTree 7 (i.val * 128) := by
  intro i
  fin_cases i
  · exact finiteCertificate0
  · exact finiteCertificate1
  · exact finiteCertificate2
  · exact finiteCertificate3
  · exact finiteCertificate4
  · exact finiteCertificate5
  · exact finiteCertificate6
  · exact finiteCertificate7
  · exact finiteCertificate8
  · exact finiteCertificate9
  · exact finiteCertificate10
  · exact finiteCertificate11
  · exact finiteCertificate12
  · exact finiteCertificate13
  · exact finiteCertificate14
  · exact finiteCertificate15
  · exact finiteCertificate16
  · exact finiteCertificate17
  · exact finiteCertificate18
  · exact finiteCertificate19
  · exact finiteCertificate20
  · exact finiteCertificate21
  · exact finiteCertificate22
  · exact finiteCertificate23
  · exact finiteCertificate24
  · exact finiteCertificate25
  · exact finiteCertificate26
  · exact finiteCertificate27
  · exact finiteCertificate28
  · exact finiteCertificate29
  · exact finiteCertificate30
  · exact finiteCertificate31

private theorem screen_passes {n : ℕ}
    (hn : 0 < n) (hu : n ≤ 1048576) : screen n = true := by
  let b := (n - 1) / 256
  have hb : b < 4096 := by dsimp [b]; omega
  let i : Fin 32 := ⟨b / 128, by omega⟩
  have hl : i.val * 128 ≤ b := by dsimp [i]; omega
  have hu' : b < i.val * 128 + 2^7 := by dsimp [i]; norm_num; omega
  have ht := blockTree_sound (finite_certificate i) hl hu'
  apply checkRun_sound ht <;> dsimp [b] <;> omega

private theorem cap_powers : ∀ p : Fin 53, ∀ k : Fin 21,
    p.val.Prime → p.val ^ k.val ≤ 1048576 → p.val ^ k.val ∣ smoothCap := by
  decide +kernel

/-- A number in the finite range which does not divide the cap has a prime factor at least 53. -/
private theorem large_factor {n : ℕ} (hn : 0 < n) (hu : n ≤ 1048576) (hc : ¬ n ∣ smoothCap) :
    ∃ p, p.Prime ∧ 53 ≤ p ∧ p ∣ n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hc
  push Not at hc
  obtain ⟨p,k,hp,hpk,hnot⟩ := hc
  have hkpos : k ≠ 0 := by rintro rfl; simp at hnot
  have hpow := (Nat.le_of_dvd hn hpk).trans hu
  have hk : k < 21 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left hp.two_le k
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hbig : 53 ≤ p := by
    by_contra! h
    exact hnot (cap_powers ⟨_,h⟩ ⟨_,hk⟩ hp hpow)
  exact ⟨p,hp,hbig,(dvd_pow_self p hkpos).trans hpk⟩

private theorem small_cofactor {m : ℕ} (hm : 0 < m) (hu : m ≤ 2474) :
    5 * sigma m ≤ 18 * m := by
  have cert : ∀ i : Fin 10, checkRun (fun k => decide (5 * fastSigma k ≤ 18 * k))
      248 (248 * i.val + 1) = true := by
    intro i
    fin_cases i <;> decide +kernel
  let i : Fin 10 := ⟨(m-1)/248, by omega⟩
  have hit := checkRun_sound (n := m) (cert i) (by dsimp [i]; omega) (by dsimp [i]; omega)
  simpa only [fastSigma_eq m, decide_eq_true_eq] using hit

set_option maxHeartbeats 3200000 in
private theorem broad_cofactor {m : ℕ} (hm : 0 < m) (hu : m ≤ 19784) :
    sigma m ≤ 4 * m := by
  have cert : ∀ i : Fin 80, checkRun (fun k => decide (fastSigma k ≤ 4 * k))
      248 (248 * i.val + 1) = true := by
    intro i
    fin_cases i <;> decide +kernel
  let i : Fin 80 := ⟨(m-1)/248, by omega⟩
  have hit := checkRun_sound (n := m) (cert i) (by dsimp [i]; omega) (by dsimp [i]; omega)
  simpa only [fastSigma_eq m, decide_eq_true_eq] using hit

private theorem prime_power_bound {p : ℕ} (hp : p.Prime) (hbig : 53 ≤ p) (k : ℕ) :
    52 * sigma (p^k) + 1 ≤ 53 * p^k := by
  simp only [sigma, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith only [ih, Nat.mul_le_mul_right (p^k) hbig]

set_option maxHeartbeats 1200000 in
private theorem rough_bound {n p : ℕ} (hn : 0 < n) (hu : n ≤ 1048576)
    (hlarge : 5040 < n) (hp : p.Prime) (hbig : 53 ≤ p) (hd : p ∣ n) : 1000 * sigma n < band n * n := by
  let k := n.factorization p
  let m := n / p^k
  have hmul : p^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : 0 < m := Nat.ordCompl_pos p hn.ne'
  have hk : k ≠ 0 := (hp.factorization_pos_of_dvd hn.ne' hd).ne'
  have hpk : p ≤ p^k := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)
  have hprod := Nat.mul_le_mul_right m (hbig.trans hpk)
  have hmLimit : m ≤ 19784 := by omega
  have hsig : sigma n = sigma (p^k) * sigma m := by
    conv_lhs => rw [← hmul]
    exact Nat.Coprime.sum_divisors_mul ((Nat.coprime_ordCompl hp hn.ne').pow_left k)
  have h₁ := prime_power_bound hp hbig k
  rw [hsig]
  by_cases hsmall : n ≤ 131072
  · have h₂ := small_cofactor hm (by omega)
    have hmax := Nat.mul_le_mul (show 52 * sigma (p^k) ≤ 53 * p^k by omega) h₂
    have hband : 3768 ≤ band n := by unfold band; split_ifs <;> omega
    have hb := Nat.mul_le_mul_right n hband
    nlinarith only [hmax, hb, hmul, hn]
  · have h₂ := broad_cofactor hm hmLimit
    have hmax := Nat.mul_le_mul (show 52 * sigma (p^k) ≤ 53 * p^k by omega) h₂
    have hband : 4296 ≤ band n := by unfold band; split_ifs <;> omega
    have hb := Nat.mul_le_mul_right n hband
    nlinarith only [hmax, hb, hmul, hn]

private theorem unscreen {n : ℕ} (hn : 0 < n) (hu : n ≤ 1048576) (h : screen n = true) :
    testValue n = true := by
  unfold screen at h
  split at h
  · exact h
  · rename_i hskip
    have hc : ¬ n ∣ smoothCap := fun hd => hskip (Or.inr (Nat.mod_eq_zero_of_dvd hd))
    obtain ⟨p,hp,hbig,hd⟩ := large_factor hn hu hc
    simpa only [testValue, fastSigma_eq n, decide_eq_true_eq] using
      rough_bound hn hu (by by_contra! h; exact hskip (Or.inl h)) hp hbig hd
private theorem gamma_lower : 568/1000 < eulerMascheroniConstant := by
  have hh : (4728/1000 : ℚ) ≤ harmonic 63 := by decide +kernel
  have hh' : (4728/1000 : ℝ) ≤ (harmonic 63 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hh
  have hg := eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  rw [eulerMascheroniSeq] at hg
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.cast_add] at hg
  have hpow : (64:ℝ) = (2:ℝ)^6 := by norm_num
  rw [hpow, log_pow] at hg
  have hlow : (568/1000:ℝ) < eulerMascheroniConstant := by
    norm_num at hg
    linarith [log_two_lt_d9]
  exact hlow
private theorem exp_gamma_lower : 44/25 < exp eulerMascheroniConstant := by
  have hlow := gamma_lower
  have ht := sum_le_exp_of_nonneg (by norm_num : 0 ≤ (568/1000 : ℝ)) 5
  simp_rw [Finset.sum_range_succ] at ht
  norm_num at ht
  exact lt_trans (by linarith : (44/25:ℝ) < exp (568/1000)) (exp_lt_exp.mpr hlow)


private theorem scale_log_lower (q : ℚ) (k : ℕ) (lo : ℚ) (hq : 1 ≤ q)
    (hl : lo ≤ k * (693147180/10^9 : ℚ) + Rat.logSeriesLower q 14) :
    (lo : ℝ) ≤ log ((2:ℝ)^k * q) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hq)
  rw [log_mul (by positivity) hp.ne', log_pow]
  have h := (Rat.cast_le (K:=ℝ)).2 hl
  push_cast at h
  refine h.trans (add_le_add ?_ (Rat.logSeriesLower_le_log hq 14))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [log_two_gt_d9]
private theorem log513 : ((62402757/10000000) : ℝ) ≤ log 513 := by
  convert scale_log_lower (513/512) 9 (62402757/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer513 : ((19181387/10000000) : ℝ) ≤ log (68082757/10000000) := by
  convert scale_log_lower (68082757/40000000) 2 (19181387/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell513 {n : ℕ} (hn : 513 ≤ n) :
    (3374/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log513.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (513:ℝ) ≤ n))
  have hlow : ((68082757/10000000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer513.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log840 : ((67334017/10000000) : ℝ) ≤ log 840 := by
  convert scale_log_lower (105/64) 9 (67334017/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer840 : ((9940331/5000000) : ℝ) ≤ log (73014017/10000000) := by
  convert scale_log_lower (73014017/40000000) 2 (9940331/5000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell840 {n : ℕ} (hn : 840 ≤ n) :
    (3497/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log840.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (840:ℝ) ≤ n))
  have hlow : ((73014017/10000000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer840.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log1680 : ((74265489/10000000) : ℝ) ≤ log 1680 := by
  convert scale_log_lower (105/64) 10 (74265489/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer1680 : ((10393799/5000000) : ℝ) ≤ log (79945489/10000000) := by
  convert scale_log_lower (79945489/40000000) 2 (10393799/5000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell1680 {n : ℕ} (hn : 1680 ≤ n) :
    (3657/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log1680.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (1680:ℝ) ≤ n))
  have hlow : ((79945489/10000000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer1680.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log2520 : ((3916007/500000) : ℝ) ≤ log 2520 := by
  convert scale_log_lower (315/256) 11 (3916007/500000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer2520 : ((5320583/2500000) : ℝ) ≤ log (4200007/500000) := by
  convert scale_log_lower (4200007/4000000) 3 (5320583/2500000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell2520 {n : ℕ} (hn : 2520 ≤ n) :
    (3744/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log2520.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (2520:ℝ) ≤ n))
  have hlow : ((4200007/500000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer2520.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log5040 : ((21312903/2500000) : ℝ) ≤ log 5040 := by
  convert scale_log_lower (315/256) 12 (21312903/2500000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer5040 : ((883009/400000) : ℝ) ≤ log (22732903/2500000) := by
  convert scale_log_lower (22732903/20000000) 3 (883009/400000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell5040 {n : ℕ} (hn : 5040 ≤ n) :
    (3884/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log5040.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (5040:ℝ) ≤ n))
  have hlow : ((22732903/2500000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer5040.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log10080 : ((23045771/2500000) : ℝ) ≤ log 10080 := by
  convert scale_log_lower (315/256) 13 (23045771/2500000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer10080 : ((11404921/5000000) : ℝ) ≤ log (24465771/2500000) := by
  convert scale_log_lower (24465771/20000000) 3 (11404921/5000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell10080 {n : ℕ} (hn : 10080 ≤ n) :
    (4013/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log10080.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (10080:ℝ) ≤ n))
  have hlow : ((24465771/2500000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer10080.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log27720 : ((102299093/10000000) : ℝ) ≤ log 27720 := by
  convert scale_log_lower (3465/2048) 14 (102299093/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer27720 : ((5948381/2500000) : ℝ) ≤ log (107979093/10000000) := by
  convert scale_log_lower (107979093/80000000) 3 (5948381/2500000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell27720 {n : ℕ} (hn : 27720 ≤ n) :
    (4186/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log27720.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (27720:ℝ) ≤ n))
  have hlow : ((107979093/10000000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer27720.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log55440 : ((21846113/2000000) : ℝ) ≤ log 55440 := by
  convert scale_log_lower (3465/2048) 15 (21846113/2000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem outer55440 : ((24415689/10000000) : ℝ) ≤ log (22982113/2000000) := by
  convert scale_log_lower (22982113/16000000) 3 (24415689/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
private theorem cell55440 {n : ℕ} (hn : 55440 ≤ n) :
    (4296/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log55440.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (55440:ℝ) ≤ n))
  have hlow : ((22982113/2000000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer55440.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem log262144 : ((124766489/10000000) : ℝ) ≤ log 262144 := by
  convert scale_log_lower (262144/262144) 18 (124766489/10000000)
    (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

private theorem outer262144 : ((25683777/10000000) : ℝ) ≤ log (130446489/10000000) := by
  convert scale_log_lower (130446489/80000000) 3 (25683777/10000000)
    (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

private theorem cell262144 {n : ℕ} (hn : 262144 ≤ n) :
    (4460/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log262144.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (262144:ℝ) ≤ n))
  have hlow : ((130446489/10000000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer262144.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]

private theorem log655360 : ((133929396/10000000) : ℝ) ≤ log 655360 := by
  convert scale_log_lower (655360/524288) 19 (133929396/10000000)
    (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

private theorem outer655360 : ((26362631/10000000) : ℝ) ≤ log (139609396/10000000) := by
  convert scale_log_lower (139609396/80000000) 3 (26362631/10000000)
    (by decide +kernel) (by decide +kernel) using 1 <;> norm_num

private theorem cell655360 {n : ℕ} (hn : 655360 ≤ n) :
    (4600/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg (by omega : n ≠ 0)] at hE
  have hlog := log655360.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (655360:ℝ) ≤ n))
  have hlow : ((139609396/10000000):ℝ) ≤ harmonic n := by linarith only [hE,hlog,gamma_lower]
  have hout := outer655360.trans (log_le_log (by norm_num) hlow)
  linarith only [hout]
private theorem band_sound {n : ℕ} (hn : 513 ≤ n) :
    (band n : ℝ)/1000 ≤ (44/25) * log (harmonic n) := by
  unfold band
  split_ifs
  · omega
  · exact cell513 (by omega)
  · exact cell840 (by omega)
  · exact cell1680 (by omega)
  · exact cell2520 (by omega)
  · exact cell5040 (by omega)
  · exact cell10080 (by omega)
  · exact cell27720 (by omega)
  · exact cell55440 (by omega)
  · exact cell262144 (by omega)
  · exact cell655360 (by omega)

theorem target_bound : target_pred 1048576 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hu
  have hu' : n ≤ 1048576 := by exact_mod_cast hu
  simp only [one_div, harmonic_rewrite]
  by_cases h1 : n ≤ 256
  · simpa using prefix256 hn h1
  by_cases h2 : n ≤ 512
  · simpa using extension512 (by omega) h2
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnat : 1000 * sigma n < band n * n := by
    simpa only [testValue, fastSigma_eq n, decide_eq_true_eq] using
      unscreen hn0 hu' (screen_passes hn0 hu')
  have hrat : 1000 * (sigma n : ℝ) < (band n : ℝ) * n := by exact_mod_cast hnat
  have hband := mul_le_mul_of_nonneg_right (band_sound (by omega : 513 ≤ n)) hnR.le
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', if_neg hn0.ne'] at hE
  have h := exp_le_exp.mpr (by linarith only [hE] : eulerMascheroniConstant + log n ≤ harmonic n)
  rw [exp_add, exp_log hnR] at h
  have hbExp : (44/25 : ℝ) * n ≤ exp (harmonic n) :=
    (mul_le_mul_of_nonneg_right exp_gamma_lower.le hnR.le).trans h
  have hh1 : (1 : ℝ) ≤ harmonic n := by
    have h1 := harmonic_mono' hn
    norm_num [harmonic_succ] at h1
    exact_mod_cast h1
  have hfinal := mul_le_mul_of_nonneg_right hbExp (log_nonneg hh1)
  change (sigma n : ℝ) ≤ _
  linarith only [hrat,hband,hfinal,hh1]
end SharpBounds
#print axioms SharpBounds.target_bound
