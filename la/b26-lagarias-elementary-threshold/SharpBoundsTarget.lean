import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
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
private theorem cell1310720 {n : ℕ} (hn : 1310720 ≤ n) :
    (4723/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (140860870/10000000 : ℝ) ≤ log 1310720 := by
    convert scale_log_lower (1310720/1048576) 20 (140860870/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (26847191/10000000 : ℝ) ≤ log (146540870/10000000) := by
    convert scale_log_lower (146540870/80000000) 3
      (26847191/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (1310720:ℝ) ≤ n))
  have hlow : (146540870/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell2621440 {n : ℕ} (hn : 2621440 ≤ n) :
    (4804/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (147792342/10000000 : ℝ) ≤ log 2621440 := by
    convert scale_log_lower (2621440/2097152) 21 (147792342/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (27309351/10000000 : ℝ) ≤ log (153472342/10000000) := by
    convert scale_log_lower (153472342/80000000) 3
      (27309351/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (2621440:ℝ) ≤ n))
  have hlow : (153472342/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell5242880 {n : ℕ} (hn : 5242880 ≤ n) :
    (4882/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (154723814/10000000 : ℝ) ≤ log 5242880 := by
    convert scale_log_lower (5242880/4194304) 22 (154723814/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (27751092/10000000 : ℝ) ≤ log (160403814/10000000) := by
    convert scale_log_lower (160403814/160000000) 4
      (27751092/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (5242880:ℝ) ≤ n))
  have hlow : (160403814/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell10485760 {n : ℕ} (hn : 10485760 ≤ n) :
    (4956/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (161655286/10000000 : ℝ) ≤ log 10485760 := by
    convert scale_log_lower (10485760/8388608) 23 (161655286/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (28174143/10000000 : ℝ) ≤ log (167335286/10000000) := by
    convert scale_log_lower (167335286/160000000) 4
      (28174143/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (10485760:ℝ) ≤ n))
  have hlow : (167335286/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell20971520 {n : ℕ} (hn : 20971520 ≤ n) :
    (5028/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (168586757/10000000 : ℝ) ≤ log 20971520 := by
    convert scale_log_lower (20971520/16777216) 24 (168586757/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (28580020/10000000 : ℝ) ≤ log (174266757/10000000) := by
    convert scale_log_lower (174266757/160000000) 4
      (28580020/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (20971520:ℝ) ≤ n))
  have hlow : (174266757/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell41943040 {n : ℕ} (hn : 41943040 ≤ n) :
    (5096/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (175518229/10000000 : ℝ) ≤ log 41943040 := by
    convert scale_log_lower (41943040/33554432) 25 (175518229/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (28970064/10000000 : ℝ) ≤ log (181198229/10000000) := by
    convert scale_log_lower (181198229/160000000) 4
      (28970064/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (41943040:ℝ) ≤ n))
  have hlow : (181198229/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell83886080 {n : ℕ} (hn : 83886080 ≤ n) :
    (5162/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (182449701/10000000 : ℝ) ≤ log 83886080 := by
    convert scale_log_lower (83886080/67108864) 26 (182449701/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (29345464/10000000 : ℝ) ≤ log (188129701/10000000) := by
    convert scale_log_lower (188129701/160000000) 4
      (29345464/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (83886080:ℝ) ≤ n))
  have hlow : (188129701/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell167772160 {n : ℕ} (hn : 167772160 ≤ n) :
    (5226/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (189381173/10000000 : ℝ) ≤ log 167772160 := by
    convert scale_log_lower (167772160/134217728) 27 (189381173/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (29707280/10000000 : ℝ) ≤ log (195061173/10000000) := by
    convert scale_log_lower (195061173/160000000) 4
      (29707280/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (167772160:ℝ) ≤ n))
  have hlow : (195061173/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell335544320 {n : ℕ} (hn : 335544320 ≤ n) :
    (5287/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (196312645/10000000 : ℝ) ≤ log 335544320 := by
    convert scale_log_lower (335544320/268435456) 28 (196312645/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (30056460/10000000 : ℝ) ≤ log (201992645/10000000) := by
    convert scale_log_lower (201992645/160000000) 4
      (30056460/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (335544320:ℝ) ≤ n))
  have hlow : (201992645/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell671088640 {n : ℕ} (hn : 671088640 ≤ n) :
    (5347/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (203244116/10000000 : ℝ) ≤ log 671088640 := by
    convert scale_log_lower (671088640/536870912) 29 (203244116/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (30393859/10000000 : ℝ) ≤ log (208924116/10000000) := by
    convert scale_log_lower (208924116/160000000) 4
      (30393859/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (671088640:ℝ) ≤ n))
  have hlow : (208924116/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell1342177280 {n : ℕ} (hn : 1342177280 ≤ n) :
    (5404/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (210175588/10000000 : ℝ) ≤ log 1342177280 := by
    convert scale_log_lower (1342177280/1073741824) 30 (210175588/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (30720244/10000000 : ℝ) ≤ log (215855588/10000000) := by
    convert scale_log_lower (215855588/160000000) 4
      (30720244/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (1342177280:ℝ) ≤ n))
  have hlow : (215855588/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell2684354560 {n : ℕ} (hn : 2684354560 ≤ n) :
    (5460/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (217107060/10000000 : ℝ) ≤ log 2684354560 := by
    convert scale_log_lower (2684354560/2147483648) 31 (217107060/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (31036312/10000000 : ℝ) ≤ log (222787060/10000000) := by
    convert scale_log_lower (222787060/160000000) 4
      (31036312/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (2684354560:ℝ) ≤ n))
  have hlow : (222787060/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell5368709120 {n : ℕ} (hn : 5368709120 ≤ n) :
    (5514/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (224038532/10000000 : ℝ) ≤ log 5368709120 := by
    convert scale_log_lower (5368709120/4294967296) 32 (224038532/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (31342695/10000000 : ℝ) ≤ log (229718532/10000000) := by
    convert scale_log_lower (229718532/160000000) 4
      (31342695/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (5368709120:ℝ) ≤ n))
  have hlow : (229718532/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell10737418240 {n : ℕ} (hn : 10737418240 ≤ n) :
    (5566/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (230970004/10000000 : ℝ) ≤ log 10737418240 := by
    convert scale_log_lower (10737418240/8589934592) 33 (230970004/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (31639970/10000000 : ℝ) ≤ log (236650004/10000000) := by
    convert scale_log_lower (236650004/160000000) 4
      (31639970/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (10737418240:ℝ) ≤ n))
  have hlow : (236650004/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell21474836480 {n : ℕ} (hn : 21474836480 ≤ n) :
    (5617/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (237901475/10000000 : ℝ) ≤ log 21474836480 := by
    convert scale_log_lower (21474836480/17179869184) 34 (237901475/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (31928662/10000000 : ℝ) ≤ log (243581475/10000000) := by
    convert scale_log_lower (243581475/160000000) 4
      (31928662/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (21474836480:ℝ) ≤ n))
  have hlow : (243581475/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell42949672960 {n : ℕ} (hn : 42949672960 ≤ n) :
    (5666/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (244832947/10000000 : ℝ) ≤ log 42949672960 := by
    convert scale_log_lower (42949672960/34359738368) 35 (244832947/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (32209254/10000000 : ℝ) ≤ log (250512947/10000000) := by
    convert scale_log_lower (250512947/160000000) 4
      (32209254/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (42949672960:ℝ) ≤ n))
  have hlow : (250512947/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell85899345920 {n : ℕ} (hn : 85899345920 ≤ n) :
    (5714/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (251764419/10000000 : ℝ) ≤ log 85899345920 := by
    convert scale_log_lower (85899345920/68719476736) 36 (251764419/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (32482186/10000000 : ℝ) ≤ log (257444419/10000000) := by
    convert scale_log_lower (257444419/160000000) 4
      (32482186/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (85899345920:ℝ) ≤ n))
  have hlow : (257444419/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell171798691840 {n : ℕ} (hn : 171798691840 ≤ n) :
    (5761/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (258695891/10000000 : ℝ) ≤ log 171798691840 := by
    convert scale_log_lower (171798691840/137438953472) 37 (258695891/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (32747867/10000000 : ℝ) ≤ log (264375891/10000000) := by
    convert scale_log_lower (264375891/160000000) 4
      (32747867/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (171798691840:ℝ) ≤ n))
  have hlow : (264375891/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell343597383680 {n : ℕ} (hn : 343597383680 ≤ n) :
    (5807/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (265627363/10000000 : ℝ) ≤ log 343597383680 := by
    convert scale_log_lower (343597383680/274877906944) 38 (265627363/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (33006671/10000000 : ℝ) ≤ log (271307363/10000000) := by
    convert scale_log_lower (271307363/160000000) 4
      (33006671/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (343597383680:ℝ) ≤ n))
  have hlow : (271307363/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

private theorem cell687194767360 {n : ℕ} (hn : 687194767360 ≤ n) :
    (5851/1000 : ℝ) ≤ (44/25) * log (harmonic n) := by
  have hlog : (272558834/10000000 : ℝ) ≤ log 687194767360 := by
    convert scale_log_lower (687194767360/549755813888) 39 (272558834/10000000)
      (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hout : (33258946/10000000 : ℝ) ≤ log (278238834/10000000) := by
    convert scale_log_lower (278238834/160000000) 4
      (33258946/10000000) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
  have hpos : n ≠ 0 := by omega
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hpos] at hE
  have hl := hlog.trans (log_le_log (by norm_num) (by exact_mod_cast hn : (687194767360:ℝ) ≤ n))
  have hlow : (278238834/10000000 : ℝ) ≤ harmonic n := by linarith only [hE, hl, gamma_lower]
  have hfinal := hout.trans (log_le_log (by norm_num) hlow)
  linarith only [hfinal]

end SharpBounds

namespace SharpBounds

open Finset


noncomputable def normalizedSigma (n : ℕ) : ℝ := (sigma n : ℝ) / (n : ℝ)

theorem normalizedSigma_nonneg (n : ℕ) : 0 ≤ normalizedSigma n := by
  unfold normalizedSigma
  positivity

theorem normalizedSigma_mul {m n : ℕ} (h : m.Coprime n) :
    normalizedSigma (m * n) = normalizedSigma m * normalizedSigma n := by
  simp only [normalizedSigma, sigma, Nat.Coprime.sum_divisors_mul h, Nat.cast_mul,
    mul_div_mul_comm]

private theorem prime_power_normalized {p : ℕ} (hp : p.Prime) (k : ℕ) :
    normalizedSigma (p ^ k) = ∑ j ∈ range (k+1), 1 / (p : ℝ)^j := by
  simp only [normalizedSigma, sigma, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow, Finset.sum_div]
  have hr := Finset.sum_range_reflect
    (fun i => (p : ℝ)^i / (p : ℝ)^k) (k+1)
  rw [← hr]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply (div_eq_div_iff (pow_pos hp' k).ne' (pow_pos hp' j).ne').2
  rw [← pow_add, Nat.add_sub_cancel, Nat.sub_add_cancel hjk, one_mul]

/- @donor: normalized-prime-power-monotonicity | Replacing a prime by a smaller prime increases the normalized divisor sum at fixed exponent. -/
theorem normalizedSigma_prime_power_antitone {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (k : ℕ) : normalizedSigma (q ^ k) ≤ normalizedSigma (p ^ k) := by
  rw [prime_power_normalized hp, prime_power_normalized hq]
  apply Finset.sum_le_sum
  intro j _
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  exact one_div_le_one_div_of_le (pow_pos hp' j) (pow_le_pow_left₀ hp'.le hpq' j)

example : normalizedSigma (13 ^ 4) ≤ normalizedSigma (11 ^ 4) :=
  normalizedSigma_prime_power_antitone (by decide) (by decide) (by decide) 4
/- @end_donor -/

noncomputable def canonicalProduct : ℕ → List ℕ → ℕ
  | _, [] => 1
  | i, e :: es => Nat.nth Nat.Prime i ^ e * canonicalProduct (i + 1) es

noncomputable def canonicalRatio : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, e :: es => normalizedSigma (Nat.nth Nat.Prime i ^ e) * canonicalRatio (i + 1) es

/-- The smallest remaining prime may be replaced by the corresponding initial prime.
Stripping its full power leaves a cofactor whose remaining primes are all larger. -/
theorem compress_prime_support (n i : ℕ) (hn : 0 < n)
    (hmin : ∀ q, q.Prime → q ∣ n → Nat.nth Nat.Prime i ≤ q) :
    ∃ es : List ℕ, (∀ e ∈ es, 0 < e) ∧
      canonicalProduct i es ≤ n ∧ normalizedSigma n ≤ canonicalRatio i es := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst n
      exact ⟨[], by simp [canonicalProduct, canonicalRatio, normalizedSigma, sigma]⟩
    let p := n.minFac
    let k := n.factorization p
    let m := n / p^k
    have hp : p.Prime := Nat.minFac_prime hn1
    have hd : p ∣ n := Nat.minFac_dvd n
    have hpk : p ≤ p^k := by
      simpa using Nat.pow_le_pow_right hp.pos (hp.factorization_pos_of_dvd hn.ne' hd)
    have hm : 0 < m := Nat.ordCompl_pos p hn.ne'
    have heq : p^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hlt : m < n := by
      have ht := Nat.mul_le_mul_right m (hp.two_le.trans hpk)
      omega
    have hr : ∀ q, q.Prime → q ∣ m → Nat.nth Nat.Prime (i+1) ≤ q := by
      intro q hq hdq
      apply (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).2
      have hqn := hdq.trans (Nat.ordCompl_dvd n p)
      have hqp : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
      have hne : p ≠ q := by
        rintro rfl
        exact Nat.not_dvd_ordCompl hp hn.ne' hdq
      exact (hmin p hp hd).trans_lt (lt_of_le_of_ne hqp hne)
    obtain ⟨es, hes, hv, hs⟩ := ih m hlt (i+1) hm hr
    have hbase := hmin p hp hd
    have hpbase := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    refine ⟨k :: es, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hp.factorization_pos_of_dvd hn.ne' hd
      · exact hes _ he
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hbase k) hv).trans_eq heq
    · change normalizedSigma n ≤
        normalizedSigma (Nat.nth Nat.Prime i ^ k) * canonicalRatio (i+1) es
      rw [← heq, normalizedSigma_mul ((Nat.coprime_ordCompl hp hn.ne').pow_left k)]
      exact mul_le_mul (normalizedSigma_prime_power_antitone hpbase hp hbase k)
        hs (normalizedSigma_nonneg m) (normalizedSigma_nonneg _)

end SharpBounds


namespace SharpBounds

open Finset

private def primeTable (i : ℕ) : ℕ :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] : List ℕ).getD i 2

private theorem primeTable_eq (i : Fin 12) : primeTable i = Nat.nth Nat.Prime i := by
  have hp : Nat.Prime (primeTable i) := by fin_cases i <;> decide +kernel
  have hc : Nat.count Nat.Prime (primeTable i) = i := by fin_cases i <;> decide +kernel
  exact (Nat.nth_count hp).symm.trans (congrArg (Nat.nth Nat.Prime) hc)

private theorem primeTable_two_le {i : ℕ} (hi : i < 12) : 2 ≤ primeTable i := by
  rw [primeTable_eq ⟨i,hi⟩]
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).two_le

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geom p e * p + 1

private theorem geom_eq (p e : ℕ) : geom p e = ∑ k ∈ range (e+1), p^k := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun k => p^k) (e+1)]
    simp only [pow_succ, Finset.sum_mul, pow_zero]

private def checkedProduct : ℕ → List ℕ → ℕ
  | _, [] => 1
  | i, e :: es => (primeTable i)^e * checkedProduct (i+1) es

private def checkedSigma : ℕ → List ℕ → ℕ
  | _, [] => 1
  | i, e :: es => geom (primeTable i) e * checkedSigma (i+1) es

private theorem checkedProduct_pos {i : ℕ} {es : List ℕ} (h : i+es.length ≤ 12) :
    0 < checkedProduct i es := by
  induction es generalizing i with
  | nil => simp [checkedProduct]
  | cons e es ih =>
    simp only [checkedProduct, List.length_cons] at *
    have hp : 0 < primeTable i := lt_of_lt_of_le (by decide) (primeTable_two_le (by omega))
    exact Nat.mul_pos (pow_pos hp _) (ih (by omega))

private theorem checkedProduct_eq {i : ℕ} {es : List ℕ} (h : i+es.length ≤ 12) :
    checkedProduct i es = canonicalProduct i es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    have hi : i < 12 := by simp at h; omega
    simp only [checkedProduct, canonicalProduct]
    rw [primeTable_eq ⟨i,hi⟩, ih (by simp at h; omega)]

private theorem canonicalRatio_eq {i : ℕ} {es : List ℕ} (h : i+es.length ≤ 12) :
    canonicalRatio i es = (checkedSigma i es : ℝ) / (checkedProduct i es : ℝ) := by
  induction es generalizing i with
  | nil => simp [canonicalRatio, checkedSigma, checkedProduct]
  | cons e es ih =>
    have hi : i < 12 := by simp at h; omega
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    simp only [canonicalRatio, checkedSigma, checkedProduct, Nat.cast_mul]
    rw [ih (by simp at h; omega), primeTable_eq ⟨i,hi⟩, normalizedSigma, ← mul_div_mul_comm]
    congr 1
    simp only [sigma, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, geom_eq]

private noncomputable def primorial : ℕ → ℕ → ℕ
  | _, 0 => 1
  | i, k+1 => Nat.nth Nat.Prime i * primorial (i+1) k

private theorem canonicalProduct_pos (i : ℕ) (es : List ℕ) :
    0 < canonicalProduct i es := by
  induction es generalizing i with
  | nil => simp [canonicalProduct]
  | cons e es ih =>
    exact Nat.mul_pos
      (pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos e) (ih (i+1))

private theorem primorial_le_canonicalProduct (i k : ℕ) (es : List ℕ)
    (hlen : k ≤ es.length) (hes : ∀ e ∈ es, 0 < e) :
    primorial i k ≤ canonicalProduct i es := by
  induction k generalizing i es with
  | zero => exact canonicalProduct_pos i es
  | succ k ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
      have he := hes e (by simp)
      have hpow : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime i ^ e := by
        simpa using Nat.pow_le_pow_right hp.pos he
      have htail := ih (i+1) es (by simpa [List.length_cons] using hlen)
        (fun x hx => hes x (List.mem_cons_of_mem _ hx))
      exact Nat.mul_le_mul hpow htail

private theorem primorial12 : primorial 0 12 = 7420738134810 := by
  simp only [primorial]
  have h0 := primeTable_eq (0 : Fin 12)
  have h1 := primeTable_eq (1 : Fin 12)
  have h2 := primeTable_eq (2 : Fin 12)
  have h3 := primeTable_eq (3 : Fin 12)
  have h4 := primeTable_eq (4 : Fin 12)
  have h5 := primeTable_eq (5 : Fin 12)
  have h6 := primeTable_eq (6 : Fin 12)
  have h7 := primeTable_eq (7 : Fin 12)
  have h8 := primeTable_eq (8 : Fin 12)
  have h9 := primeTable_eq (9 : Fin 12)
  have h10 := primeTable_eq (10 : Fin 12)
  have h11 := primeTable_eq (11 : Fin 12)
  norm_num [primeTable] at h5 h6 h7 h8 h9 h10 h11
  norm_num [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, primeTable]

private theorem canonicalLength {es : List ℕ} (h : canonicalProduct 0 es ≤ 10^12)
    (hes : ∀ e ∈ es, 0 < e) : es.length ≤ 11 := by
  by_contra! hl
  have hp := primorial_le_canonicalProduct 0 12 es (by omega) hes
  rw [primorial12] at hp
  omega

private def checkExponents (p m : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    if m*p^lo ≤ 10^12 then test lo && checkExponents p m test fuel (lo+1) else true

private theorem checkExponents_sound {p m fuel lo e : ℕ} {test : ℕ → Bool}
    (hp : 0 < p) (h : checkExponents p m test fuel lo = true)
    (hl : lo ≤ e) (hu : e < lo+fuel) (hcap : m*p^e ≤ 10^12) : test e = true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    have hle := (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hl)).trans hcap
    rw [checkExponents, ite_eq_left hle, Bool.and_eq_true_iff] at h
    by_cases he : lo = e
    · exact he ▸ h.1
    · exact ih h.2 (by omega) (by omega)

private theorem checkExponents_complete {p m fuel lo : ℕ} {test : ℕ → Bool}
    (h : ∀ e, lo ≤ e → e < lo+fuel → m*p^e ≤ 10^12 → test e = true) :
    checkExponents p m test fuel lo = true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    rw [checkExponents]; split
    · rw [Bool.and_eq_true_iff]
      exact ⟨h lo le_rfl (by omega) (by assumption),
        ih (fun e hl hu hcap => h e (by omega) (by omega) hcap)⟩
    · rfl

private def checkCanonical (good : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, m, s => good m s
  | fuel+1, i, m, s => good m s &&
    checkExponents (primeTable i) m
      (fun e => checkCanonical good fuel (i+1) (m * (primeTable i)^e) (s * geom (primeTable i) e))
      39 1

private theorem checkCanonical_sound {good : ℕ → ℕ → Bool} {es : List ℕ}
    {fuel i m s : ℕ} (h : checkCanonical good fuel i m s = true)
    (hdepth : es.length ≤ fuel) (hi : i+fuel ≤ 12) (hm : 0 < m)
    (hes : ∀ e ∈ es, 0 < e) (hcap : m * checkedProduct i es ≤ 10^12) :
    good (m * checkedProduct i es) (s * checkedSigma i es) = true := by
  induction es generalizing fuel i m s with
  | nil =>
    cases fuel
    · simpa only [checkCanonical, checkedProduct, checkedSigma, Nat.mul_one] using h
    · simpa only [checkedProduct, checkedSigma, Nat.mul_one] using (Bool.and_eq_true_iff.1 h).1
  | cons e es ih =>
    simp only [List.length_cons] at hdepth
    cases fuel with
    | zero => omega
    | succ fuel =>
      let p := primeTable i
      have hp : 2 ≤ p := primeTable_two_le (by omega)
      have he : 0 < e := hes e (by simp)
      have ht := checkedProduct_pos (i := i+1) (es := es) (by omega)
      change m * (p^e * checkedProduct (i+1) es) ≤ 10^12 at hcap
      have hstep : m*p^e ≤ 10^12 := by
        exact (Nat.le_mul_of_pos_right _ ht).trans (by simpa only [Nat.mul_assoc] using hcap)
      have heMax : e < 40 := by
        by_contra! hn
        have hs := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
          (Nat.pow_le_pow_left hp e)
        have h1 := (Nat.mul_le_mul_right (p^e) hm).trans hstep
        omega
      have hnext := checkExponents_sound (lt_of_lt_of_le (by decide : 0 < 2) hp)
        (Bool.and_eq_true_iff.1 h).2 he (by omega : e < 1 + 39) hstep
      have hd := ih hnext (by omega) (by omega) (Nat.mul_pos hm (pow_pos (by omega) _))
        (fun x hx => hes x (List.mem_cons_of_mem _ hx)) (by simpa only [Nat.mul_assoc] using hcap)
      simpa only [checkedProduct, checkedSigma, Nat.mul_assoc] using hd

end SharpBounds

namespace SharpBounds

private def bandAt (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 3374
  | (first, bound) :: rest => if first ≤ n then bound else bandAt n rest

private def lagariasBands : List (ℕ × ℕ) := [
(1, 3374),
  (840, 3497),
  (1680, 3657),
  (2520, 3744),
  (5040, 3884),
  (10080, 4013),
  (27720, 4186),
  (55440, 4296),
  (262144, 4460),
  (655360, 4600),
  (1310720, 4723),
  (2621440, 4804),
  (5242880, 4882),
  (10485760, 4956),
  (20971520, 5028),
  (41943040, 5096),
  (83886080, 5162),
  (167772160, 5226),
  (335544320, 5287),
  (671088640, 5347),
  (1342177280, 5404),
  (2684354560, 5460),
  (5368709120, 5514),
  (10737418240, 5566),
  (21474836480, 5617),
  (42949672960, 5666),
  (85899345920, 5714),
  (171798691840, 5761),
  (343597383680, 5807),
  (687194767360, 5851)
]

private def compressedBand (n : ℕ) : ℕ := bandAt n lagariasBands.reverse

private def compressedGood (n s : ℕ) : Bool := decide (1000 * s ≤ compressedBand n * n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem compressedGood_verified : checkCanonical compressedGood 11 0 1 1 = true := by
  change compressedGood 1 1 &&
    checkExponents 2 1 (fun e => checkCanonical compressedGood 10 1 (2^e) (geom 2 e))
      39 1 = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl, checkExponents_complete ?_⟩
  intro e low high _
  interval_cases e <;> rfl

theorem compressed_ratio_band {es : List ℕ} (hes : ∀ e ∈ es, 0 < e)
    (hcap : canonicalProduct 0 es ≤ 10^12) :
    canonicalRatio 0 es ≤ (compressedBand (canonicalProduct 0 es) : ℝ) / 1000 := by
  have hlength := canonicalLength hcap hes
  have hcheck : checkedProduct 0 es = canonicalProduct 0 es := checkedProduct_eq (by omega)
  have hn : 0 < checkedProduct 0 es := checkedProduct_pos (by omega)
  have checked := checkCanonical_sound compressedGood_verified hlength (by decide) (by decide)
    hes (by simpa [hcheck] using hcap)
  simp only [Nat.one_mul, compressedGood, decide_eq_true_eq] at checked
  have hreal : 1000 * (checkedSigma 0 es : ℝ) ≤
      (compressedBand (checkedProduct 0 es) : ℝ) * (checkedProduct 0 es : ℝ) := by
    exact_mod_cast checked
  rw [canonicalRatio_eq (by omega), ← hcheck]
  exact (div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)).mpr (by linarith only [hreal])

end SharpBounds

#print axioms SharpBounds.compressed_ratio_band

namespace SharpBounds

open Real Finset

private theorem bandAt_sound {n m : ℕ} (hm : m ≤ n) (hn : 513 ≤ n)
    {bands : List (ℕ × ℕ)}
    (bounds : ∀ a b, (a,b) ∈ bands → a ≤ n → (b : ℝ)/1000 ≤ (44/25) * log (harmonic n)) :
    (bandAt m bands : ℝ)/1000 ≤ (44/25) * log (harmonic n) := by
  induction bands with
  | nil => exact cell513 hn
  | cons ab rest ih =>
    obtain ⟨a,b⟩ := ab
    rw [bandAt]
    split
    · exact bounds a b (by simp) ((by assumption : a ≤ m).trans hm)
    · exact ih (fun a b h => bounds a b (List.mem_cons_of_mem _ h))

private theorem compressedBand_sound {n m : ℕ} (hm : m ≤ n) (hn : 513 ≤ n) :
    (compressedBand m : ℝ)/1000 ≤ (44/25) * log (harmonic n) := by
  apply bandAt_sound hm hn
  intro a b h ha
  have hmem : (a,b) ∈ lagariasBands := List.mem_reverse.mp h
  simp only [lagariasBands, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals cases h
  · exact cell513 hn
  · exact cell840 ha
  · exact cell1680 ha
  · exact cell2520 ha
  · exact cell5040 ha
  · exact cell10080 ha
  · exact cell27720 ha
  · exact cell55440 ha
  · exact cell262144 ha
  · exact cell655360 ha
  · exact cell1310720 ha
  · exact cell2621440 ha
  · exact cell5242880 ha
  · exact cell10485760 ha
  · exact cell20971520 ha
  · exact cell41943040 ha
  · exact cell83886080 ha
  · exact cell167772160 ha
  · exact cell335544320 ha
  · exact cell671088640 ha
  · exact cell1342177280 ha
  · exact cell2684354560 ha
  · exact cell5368709120 ha
  · exact cell10737418240 ha
  · exact cell21474836480 ha
  · exact cell42949672960 ha
  · exact cell85899345920 ha
  · exact cell171798691840 ha
  · exact cell343597383680 ha
  · exact cell687194767360 ha

theorem target_bound : target_pred 1000000000000 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hu
  have hu' : n ≤ 10^12 := by exact_mod_cast hu
  simp only [one_div, harmonic_rewrite]
  by_cases h1 : n ≤ 256
  · simpa using prefix256 hn h1
  by_cases h2 : n ≤ 512
  · simpa using extension512 (by omega) h2
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨es, he, hmn, hs⟩ := compress_prime_support n 0 hn0
    (fun p hp _ => by simpa using hp.two_le)
  have hcomp := compressed_ratio_band he (hmn.trans hu')
  have hband := compressedBand_sound hmn (by omega : 513 ≤ n)
  have hrat : (sigma n : ℝ) / (n : ℝ) ≤ (44/25) * log (harmonic n) :=
    hs.trans (hcomp.trans hband)
  have hσ := (div_le_iff₀ hnR).mp hrat
  have hE := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq', ite_eq_right hn0.ne'] at hE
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
  nlinarith only [hσ, hfinal, hh1]

end SharpBounds

#print axioms SharpBounds.target_bound
