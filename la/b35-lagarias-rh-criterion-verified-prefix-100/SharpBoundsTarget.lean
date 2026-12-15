import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 16384

namespace SharpBounds

/-- Lagarias (2002) Elementary RH Criterion Prefix: σ(n) ≤ H_n + exp(H_n) ln(H_n) Verified for All 1 ≤ n ≤ C (`For every 2 <= n <= C, sigma(n) <= H_n + exp(H_n) * log(H_n)  (Lagarias 2002 gamma-free RH criterion)`). -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ C → (ArithmeticFunction.sigma 1 n : ℝ) ≤ ((Finset.Icc 1 n).sum (fun k => (1 : ℝ) / (k : ℝ))) + Real.exp ((Finset.Icc 1 n).sum (fun k => (1 : ℝ) / (k : ℝ))) * Real.log ((Finset.Icc 1 n).sum (fun k => (1 : ℝ) / (k : ℝ)))

end SharpBounds

/- Reuse the verified Stage 1 prefix through 256 and its block soundness theorem. -/
namespace SharpBounds

/-- Airtight Mathlib-bound spec: Lagarias's elementary RH inequality
    `σ(n) ≤ H_n + exp(H_n) * log(H_n)` holds for every integer `1 ≤ n ≤ N`
    (verified horizon `N`; holding for all `n ≥ 1` is equivalent to RH!). -/
def B22LagariasHarmonicElemN60Bound (N : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ N →
    let H : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹
    ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ H + Real.exp H * Real.log H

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

/- Structural trial division adapted from @CrazyChao, CrowdSharp record 2263. -/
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
  if n % 2 = 0 then 2 else trial n (if n ≤ 2048 then 24 else n) 3

private theorem firstFactor_eq (n : ℕ) : firstFactor n = n.minFac := by
  rw [firstFactor, Nat.minFac_eq]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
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
  if n = 0 then 0 else
    let ps := factors (if n ≤ 2048 then 12 else n+1) n
    ∏ p ∈ ps.toFinset, ∑ k ∈ Finset.range (ps.count p + 1), p ^ k

private theorem fastSigma_eq (n : ℕ) : fastSigma n = ∑ d ∈ n.divisors, d := by
  by_cases hn : n = 0
  · simp [hn, fastSigma]
  rw [fastSigma, if_neg hn]
  have h : n < 2 ^ (if n ≤ 2048 then 12 else n+1) := by
    split
    · norm_num; omega
    · exact (Nat.lt_two_pow_self ..).trans_le (by simp [pow_succ])
  simp only [factors_eq _ n h, Nat.primeFactorsList_count_eq, Nat.sum_divisors hn,
    Nat.primeFactors]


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
      simpa only [NatCheck, decide_eq_true_eq, fastSigma_eq] using ha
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

set_option maxHeartbeats 600000 in
private theorem checked513 {n : ℕ} (hl : 513 ≤ n) (hu : n < 597) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 513 84 1 0 1680 1 24 18 (68183/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked597 {n : ℕ} (hl : 597 ≤ n) (hu : n < 681) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 597 84 1 0 2016 1 24 18 (69698/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked681 {n : ℕ} (hl : 681 ≤ n) (hu : n < 720) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 681 39 1 0 1820 1 24 18 (71014/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked720 {n : ℕ} (hl : 720 ≤ n) (hu : n < 804) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 720 84 1 0 2418 1 24 18 (71570/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked804 {n : ℕ} (hl : 804 ≤ n) (hu : n < 840) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 804 36 1 0 2232 1 24 18 (72673/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked840 {n : ℕ} (hl : 840 ≤ n) (hu : n < 924) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 840 84 1 0 2880 1 24 18 (73111/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked924 {n : ℕ} (hl : 924 ≤ n) (hu : n < 1008) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 924 84 1 0 3048 1 24 18 (74063/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1008 {n : ℕ} (hl : 1008 ≤ n) (hu : n < 1092) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1008 84 1 0 3600 1 24 18 (74933/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1092 {n : ℕ} (hl : 1092 ≤ n) (hu : n < 1176) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1092 84 1 0 3360 1 24 18 (75733/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1176 {n : ℕ} (hl : 1176 ≤ n) (hu : n < 1260) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1176 84 1 0 3844 1 24 18 (76474/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1260 {n : ℕ} (hl : 1260 ≤ n) (hu : n < 1344) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1260 84 1 0 4368 1 24 18 (77163/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1344 {n : ℕ} (hl : 1344 ≤ n) (hu : n < 1428) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1344 84 1 0 4064 1 24 18 (77808/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1428 {n : ℕ} (hl : 1428 ≤ n) (hu : n < 1512) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1428 84 1 0 4914 1 24 18 (78414/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1512 {n : ℕ} (hl : 1512 ≤ n) (hu : n < 1596) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1512 84 1 0 5040 1 24 18 (78986/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1596 {n : ℕ} (hl : 1596 ≤ n) (hu : n < 1680) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1596 84 1 0 5082 1 24 18 (79526/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1680 {n : ℕ} (hl : 1680 ≤ n) (hu : n < 1764) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1680 84 1 0 5952 1 24 18 (80039/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1764 {n : ℕ} (hl : 1764 ≤ n) (hu : n < 1848) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1764 84 1 0 6045 1 24 18 (80527/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1848 {n : ℕ} (hl : 1848 ≤ n) (hu : n < 1932) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1848 84 1 0 6120 1 24 18 (80992/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked1932 {n : ℕ} (hl : 1932 ≤ n) (hu : n < 2016) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 1932 84 1 0 6552 1 24 18 (81436/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

set_option maxHeartbeats 600000 in
private theorem checked2016 {n : ℕ} (hl : 2016 ≤ n) (hu : n < 2049) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  exact block_lower 2016 33 1 0 6552 1 24 18 (81862/10000) (n := n)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hl (by omega)

private theorem extension2048 {n : ℕ} (hn : 513 ≤ n) (hu : n ≤ 2048) :
    (1 * ((∑ d ∈ n.divisors, d : ℕ) : ℝ) + 0 * (n : ℝ)) / 1 ≤
      (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n) := by
  by_cases h0 : n < 597
  · exact checked513 (by omega) h0
  by_cases h1 : n < 681
  · exact checked597 (by omega) h1
  by_cases h2 : n < 720
  · exact checked681 (by omega) h2
  by_cases h3 : n < 804
  · exact checked720 (by omega) h3
  by_cases h4 : n < 840
  · exact checked804 (by omega) h4
  by_cases h5 : n < 924
  · exact checked840 (by omega) h5
  by_cases h6 : n < 1008
  · exact checked924 (by omega) h6
  by_cases h7 : n < 1092
  · exact checked1008 (by omega) h7
  by_cases h8 : n < 1176
  · exact checked1092 (by omega) h8
  by_cases h9 : n < 1260
  · exact checked1176 (by omega) h9
  by_cases h10 : n < 1344
  · exact checked1260 (by omega) h10
  by_cases h11 : n < 1428
  · exact checked1344 (by omega) h11
  by_cases h12 : n < 1512
  · exact checked1428 (by omega) h12
  by_cases h13 : n < 1596
  · exact checked1512 (by omega) h13
  by_cases h14 : n < 1680
  · exact checked1596 (by omega) h14
  by_cases h15 : n < 1764
  · exact checked1680 (by omega) h15
  by_cases h16 : n < 1848
  · exact checked1764 (by omega) h16
  by_cases h17 : n < 1932
  · exact checked1848 (by omega) h17
  by_cases h18 : n < 2016
  · exact checked1932 (by omega) h18
  exact checked2016 (by omega) (by omega)

theorem target_bound : target_pred 2048 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hu
  have hu' : n ≤ 2048 := by exact_mod_cast hu
  simp only [ArithmeticFunction.sigma_one_apply, one_div, harmonic_rewrite]
  by_cases h : n ≤ 256
  · simpa using prefix256 (by omega) h
  by_cases h' : n ≤ 512
  · simpa using extension512 (by omega) h'
  · simpa using extension2048 (by omega) hu'

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
