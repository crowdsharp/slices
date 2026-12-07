/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b35-lagarias-rh-criterion-verified-prefix-100/ (or sharded slices/la/b35-lagarias-rh-criterion-verified-prefix-100/; exclude .lake/) -/

import Mathlib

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

private def NatCheck (a b c : ℕ) (n : ℕ) : Bool :=
  decide (a * (∑ d ∈ n.divisors, d) + b * n ≤ c)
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
      exact of_decide_eq_true ha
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

theorem target_bound : target_pred 512 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hu
  have hu' : n ≤ 512 := by exact_mod_cast hu
  simp only [ArithmeticFunction.sigma_one_apply, one_div, harmonic_rewrite]
  by_cases h : n ≤ 256
  · simpa using prefix256 (by omega) h
  · simpa using extension512 (by omega) hu'
end SharpBounds
#print axioms SharpBounds.target_bound
