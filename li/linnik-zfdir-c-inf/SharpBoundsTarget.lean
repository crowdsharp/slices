/- The analytic argument is adapted from the LLS, Erdos985 and Robin components of
   https://github.com/senamakel/conjectures-lean/tree/f34a5482921096c7f0a7c40e43aca1dc21987635/conjectures .
   The compact source is adapted from the local companion to CrowdSharp record 4593
   (https://crowdsharp.org/api/export/record/4593). Upstream sources are distributed under GPLv3, with the vendored
   PrimeNumberTheoremAnd components retaining their Apache 2.0 notices. This version
   specializes the coset theorem to the sharper asymptotic least-prime coefficient. -/
module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Peel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.MetricSpace.Basic

public section

namespace SharpBounds

/-- Airtight Mathlib-bound spec: verified-GRH `ZFDir(1/2)` asymptotic Linnik constant `C_inf`
    (Batch 6 Paper 2 v3: `C_inf ≤ 81/64 = 1.265625`): under GRH, for all sufficiently large `q`
    and `gcd(a, q) = 1`, `p(q, a) ≤ C_inf * (φ(q) log q)²`. -/
def LinnikZFDirCInf (Cinf : ℝ) : Prop :=
  0 < Cinf ∧
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
  ∃ q0 : ℕ, 3 ≤ q0 ∧ ∀ q a : ℕ, q0 ≤ q → Nat.Coprime a q →
    ∃ p : ℕ, Nat.Prime p ∧ p ≡ a [MOD q] ∧
      (p : ℝ) ≤ Cinf * ((Nat.totient q : ℝ) * Real.log (q : ℝ)) ^ 2

end SharpBounds

set_option maxHeartbeats 400000

section


namespace Erdos985

/-!
# Erdős Problem 985, conditional on GRH for Dirichlet L-functions

*Reference:* <https://www.erdosproblems.com/985>

The hypothesis `DirichletLNonvanishingRightOfHalf` is copied verbatim from
`src/Statements.lean` of <https://github.com/leanprover-community/riemann-hypothesis>,
against the same Mathlib revision, so that repository's theorem
`LFunction_ne_zero_of_half_lt_re` discharges it directly.
-/

/-- GRH for Dirichlet L-functions: no `L(s, χ)` vanishes for `Re s > 1/2`
(except the pole of the trivial character at `s = 1`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0


end Erdos985

end

section


namespace Erdos985

/-!
# Bach's explicit bounds under GRH

These are Lemma 1 of K. McGown, E. Treviño, T. Trudgian, *Resolving Grosswald's conjecture
on GRH*, Funct. Approx. Comment. Math. (2016), arXiv:1508.05182, which they derive following
the proof of Lemma 2.1 in E. Bach, *Comments on search procedures for primitive roots*,
Math. Comp. 66 (1997), 1719–1727.  We use them only at integer `x ≥ 1`.

Both are proved: the non-principal part in `Erdos985.Analytic.bach_nonprincipal_of_GRH`
(`Erdos985/Analytic/ExplicitFormula.lean`) and the principal part in
`Erdos985.Analytic.bach_principal_of_GRH` (`Erdos985/Analytic/Principal.lean`), via the
Hadamard product of the completed L-function and a weighted explicit formula. This file
keeps only the definitions they share.
-/

open ArithmeticFunction Real

/-- The constant `c(p, x)` of MTT Lemma 1. -/
noncomputable def bachC (p x : ℝ) : ℝ :=
  (2 / 3) * (1 + 2 / √x + 3 / x ^ (3 / 2 : ℝ)) * (1 + (5 / 3) / Real.log p)
    + (Real.log x + 2) / (√x * Real.log p)


end Erdos985

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Logarithm estimates for Weierstrass products

This file develops the finite truncation and tail estimates for the logarithm series
`-log (1 - z)`.  These estimates are the local analytic input for bounding Weierstrass
factors and canonical products.
-/

section

open scoped BigOperators

namespace Real

/-- If `0 ≤ r ≤ 1 / 2`, then the geometric-factor denominator is bounded by `2`. -/
lemma pow_div_one_sub_le_two_mul {r : ℝ} (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (m : ℕ) :
    r ^ (m + 1) / (1 - r) ≤ 2 * r ^ (m + 1) := by
  have hpow : 0 ≤ r ^ (m + 1) := pow_nonneg hr _
  have hhalf' : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  calc
    r ^ (m + 1) / (1 - r) ≤ r ^ (m + 1) / (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left hpow (by positivity) hhalf'
    _ = 2 * r ^ (m + 1) := by ring

end Real

namespace Complex

open scoped BigOperators in
/-- On the open unit disk, `-log (1 - z)` is the `tsum` with index shift `n ↦ n + 1`. -/
lemma neg_log_one_sub_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    -log (1 - z) = ∑' n : ℕ, z ^ (n + 1) / (n + 1) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_add, Nat.cast_add, Nat.cast_one]

/-- The truncation of `-log (1 - z)`, expressed via `Complex.logTaylor`. -/
noncomputable
def partialLogSum (m : ℕ) (z : ℂ) : ℂ :=
  -logTaylor (m + 1) (-z)

@[simp]
lemma partialLogSum_zero (z : ℂ) : partialLogSum 0 z = 0 := by
  simp [partialLogSum, logTaylor_succ, logTaylor_zero]

@[simp]
lemma partialLogSum_at_zero (m : ℕ) : partialLogSum m 0 = 0 := by
  simp [partialLogSum, logTaylor_at_zero]

lemma logTaylor_succ_neg (n : ℕ) (z : ℂ) :
    logTaylor (n + 1) (-z) = logTaylor n (-z) - z ^ n / n := by
  rw [logTaylor_succ, Pi.add_apply]
  have hsign : (-1 : ℂ) ^ (n + 1) * (-z) ^ n = -z ^ n := by
    have hzpow : (-z) ^ n = (((-1 : ℂ) * z) ^ n) := by simp
    rw [hzpow, mul_pow, ← mul_assoc, ← pow_add]
    have hpow : (-1 : ℂ) ^ (n + 1 + n) = (-1 : ℂ) := by
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [show (-1 : ℂ) ^ (n + 1) * (-z) ^ n / n = -(z ^ n / n) by
    rw [hsign]
    ring]
  abel


/-- Evaluate `logTaylor` at `-z` as a finite positive-coefficient logarithm sum. -/
lemma logTaylor_neg_eq_neg_sum (m : ℕ) (z : ℂ) :
    logTaylor (m + 1) (-z) = -∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  induction m with
  | zero =>
      simp [logTaylor_succ, logTaylor_zero]
  | succ m hm =>
      rw [logTaylor_succ_neg, hm, Finset.sum_range_succ]
      have hcast : ((m + 1 : ℕ) : ℂ) = (1 + (m : ℂ)) := by
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [hcast]
      ring_nf

/-- `partialLogSum` is the partial sum `∑_{k=1}^m z^k / k`. -/
lemma partialLogSum_eq_sum (m : ℕ) (z : ℂ) :
    partialLogSum m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  simpa [partialLogSum] using congrArg Neg.neg (logTaylor_neg_eq_neg_sum m z)

lemma hasDerivAt_partialLogSum (m : ℕ) (z : ℂ) :
    HasDerivAt (partialLogSum m) (∑ j ∈ Finset.range m, z ^ j) z := by
  cases m with
  | zero =>
      have hzero : partialLogSum 0 = fun _ : ℂ ↦ (0 : ℂ) := by
        funext w
        exact partialLogSum_zero w
      simpa [hzero] using (hasDerivAt_const z (c := (0 : ℂ)))
  | succ m =>
      have hsum :
          (∑ j ∈ Finset.range (m + 1), z ^ j) =
            ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (-z) ^ j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        symm
        calc
          (-1 : ℂ) ^ j * (-z) ^ j = (-1 : ℂ) ^ j * (((-1 : ℂ) * z) ^ j) := by simp
          _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * z ^ j := by rw [mul_pow]; ring
          _ = z ^ j := by
                rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
                norm_num
      rw [hsum]
      simpa [partialLogSum] using!
        (((hasDerivAt_logTaylor (m + 1) (-z)).comp z (hasDerivAt_neg z)).neg)

lemma differentiable_partialLogSum (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => partialLogSum m z) := by
  intro z
  exact (hasDerivAt_partialLogSum m z).differentiableAt

/-- The tail `∑_{k>m} z^k / k`, as `∑' k, z^(m+1+k)/(m+1+k)`. -/
noncomputable
def logTail (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)

lemma summable_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (fun k => z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)) := by
  have h_geom : Summable (fun k : ℕ => ‖z‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_norm_bounded (g := fun k => ‖z‖ ^ k) h_geom ?_
  intro k
  rw [norm_div, norm_pow]
  have h1 : (1 : ℝ) ≤ (m + 1 + k : ℝ) := by
    have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
    nlinarith
  have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Complex.norm_natCast (m + 1 + k))
  rw [hnorm]
  calc
    ‖z‖ ^ (m + 1 + k) / (m + 1 + k : ℝ) ≤ ‖z‖ ^ (m + 1 + k) := by
      exact div_le_self (pow_nonneg (norm_nonneg z) _) h1
    _ = ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by rw [pow_add]
    _ ≤ 1 * ‖z‖ ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (le_of_lt hz)
    _ = ‖z‖ ^ k := one_mul _

/-- A coarse geometric-series bound for the logarithm tail. This intentionally drops the
extra denominator `m + 1 + k`; the weaker estimate is the form used by the Weierstrass-factor
bounds below. -/
lemma norm_logTail_le {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖logTail m z‖ ≤ ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
  dsimp only [logTail]
  have h_rhs_summable : Summable (fun k => ‖z‖ ^ (m + 1 + k)) := by
    simpa [pow_add] using
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ (m + 1))
  have h_norm_summable : Summable (fun k => ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h_rhs_summable
    intro k
    rw [norm_div, norm_pow]
    have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (m + 1 + k))
    rw [hnorm]
    have hm : 1 ≤ (m + 1 + k : ℝ) := by
      have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
      nlinarith
    exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
  calc
    ‖∑' k, z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖
        ≤ ∑' k, ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖ :=
          norm_tsum_le_tsum_norm h_norm_summable
    _ ≤ ∑' k, ‖z‖ ^ (m + 1 + k) := by
          refine h_norm_summable.tsum_le_tsum ?_ h_rhs_summable
          intro k
          rw [norm_div, norm_pow]
          have hm : 1 ≤ (m + 1 + k : ℝ) := by
            have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
            nlinarith
          have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
              (Complex.norm_natCast (m + 1 + k))
          rw [hnorm]
          exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
          have h_eq :
              (fun k => ‖z‖ ^ (m + 1 + k)) = fun k => ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by
            ext k
            rw [pow_add]
          rw [h_eq, tsum_mul_left]
          have h_geom := hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [h_geom.tsum_eq, div_eq_mul_inv]

lemma norm_logTail_le_two_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) (hzhalf : ‖z‖ ≤ 1 / 2) (m : ℕ) :
    ‖logTail m z‖ ≤ 2 * ‖z‖ ^ (m + 1) :=
  (norm_logTail_le hz m).trans (Real.pow_div_one_sub_le_two_mul (norm_nonneg z) hzhalf m)

lemma norm_partialLogSum_le_nat_mul_max_one_norm_pow (m : ℕ) (z : ℂ) :
    ‖partialLogSum m z‖ ≤ (m : ℝ) * max 1 (‖z‖ ^ m) := by
  have hsum :
      ‖partialLogSum m z‖ ≤ ∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ := by
    rw [partialLogSum_eq_sum]
    exact norm_sum_le _ _
  have hterm : ∀ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖ ≤ max 1 (‖z‖ ^ m) := by
    intro k hk
    rw [norm_div, norm_pow]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have hk1_nat : (1 : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      exact_mod_cast hk1_nat
    have hdenom : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (k + 1))
    have hk_le : k + 1 ≤ m := Nat.succ_le_iff.2 (Finset.mem_range.1 hk)
    have hpow_le : ‖z‖ ^ (k + 1) ≤ max 1 (‖z‖ ^ m) := by
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      by_cases hz1 : ‖z‖ ≤ (1 : ℝ)
      · have : ‖z‖ ^ (k + 1) ≤ 1 := by exact pow_le_one₀ hz0 hz1
        exact this.trans (le_max_left _ _)
      · have hz1' : (1 : ℝ) ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz1)
        have : ‖z‖ ^ (k + 1) ≤ ‖z‖ ^ m := pow_le_pow_right₀ hz1' hk_le
        exact this.trans (le_max_right _ _)
    calc
      ‖z‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ = ‖z‖ ^ (k + 1) / ((k : ℝ) + 1) := by simp [hdenom]
      _ ≤ ‖z‖ ^ (k + 1) := by
            exact div_le_self (pow_nonneg (norm_nonneg z) _) hk1
      _ ≤ max 1 (‖z‖ ^ m) := hpow_le
  have hsum_le :
      (∑ k ∈ Finset.range m, ‖z ^ (k + 1) / (k + 1)‖) ≤
        ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) :=
    Finset.sum_le_sum (fun k hk => hterm k hk)
  have hcard : ∑ _k ∈ Finset.range m, max 1 (‖z‖ ^ m) = (m : ℝ) * max 1 (‖z‖ ^ m) := by
    simp [Finset.sum_const]
  exact hsum.trans (hsum_le.trans_eq hcard)

/-- Decompose the logarithm series into its first `m` terms and the remaining tail. -/
lemma neg_log_one_sub_eq_partialLogSum_add_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    -log (1 - z) = partialLogSum m z + logTail m z := by
  let f : ℕ → ℂ := fun k ↦ z ^ (k + 1) / ((k : ℂ) + 1)
  have h_summable : Summable f := by
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (summable_logTail hz 0)
  have h_decomp := h_summable.sum_add_tsum_nat_add m
  rw [neg_log_one_sub_eq_tsum hz, partialLogSum_eq_sum, ← h_decomp]
  congr 1
  dsimp only [logTail]
  refine tsum_congr fun k ↦ ?_
  simp only [f, Nat.cast_add]
  ring_nf

end Complex

end
end

section
/-
Copied from PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
released under Apache 2.0 license as described in the file Vendor/PNT/LICENSE.
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Norm estimates for complex analysis

Elementary norm estimates used in Cartan-style product bounds and Gamma/zeta growth arguments.
-/

section

noncomputable section

namespace Complex

variable {z : ℂ}

@[bound]
theorem neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re :=
  neg_le_of_abs_le (abs_re_le_norm z)




/-- If `‖u‖ ≥ 1`, then inverse powers of `u` have norm at most one. -/
lemma norm_inv_pow_le_one_of_one_le_norm (u : ℂ) (n : ℕ) (hu : (1 : ℝ) ≤ ‖u‖) :
    ‖(u ^ n)⁻¹‖ ≤ 1 := by
  have hge : (1 : ℝ) ≤ ‖u ^ n‖ := by
    rw [Complex.norm_pow]
    exact one_le_pow₀ hu
  calc ‖(u ^ n)⁻¹‖ = ‖(1 : ℂ) / u ^ n‖ := by rw [inv_eq_one_div]
    _ = 1 / ‖u ^ n‖ := by
        have hone : ‖(1 : ℂ)‖ = (1 : ℝ) := by simpa using Complex.norm_natCast 1
        rw [Complex.norm_div, hone]
    _ ≤ 1 := by simpa [one_div] using inv_le_one_of_one_le₀ hge



end Complex

end
end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Weierstrass elementary factors

We define the Weierstrass elementary factors
`E_m(z) = (1 - z) * exp (∑_{k=1}^m z^k / k)` (as `Complex.weierstrassFactor`) and prove basic
properties and estimates

## Main definitions

* `Complex.partialLogSum m z`: the truncation of `-log (1 - z)`, defined via `Complex.logTaylor`
* `Complex.logTail m z`: the tail `∑_{k>m} z^k / k` as a `tsum` starting at `m + 1`
* `Complex.weierstrassFactor m z`: the elementary factor `E_m(z)`

## Main results

* `Complex.weierstrassFactor_sub_one_pow_bound`: `‖E_m(z) - 1‖ ≤ 4‖z‖^(m+1)` for `‖z‖ ≤ 1 / 2`
* `Complex.weierstrassFactor_eq_exp_neg_tail`: on `‖z‖ < 1` with `z ≠ 1`,
  `E_m z = exp (-logTail m z)`
* `Complex.norm_partialLogSum_le_nat_mul_max_one_norm_pow`: a crude bound on the truncated
  logarithm series
* `Complex.log_norm_weierstrassFactor_ge_log_norm_one_sub_nat_mul_max_one_norm_pow`: a crude lower
  bound for `log ‖E_m(z)‖` used in minimum-modulus arguments
-/

section

noncomputable section

open scoped BigOperators
open Set

namespace Complex

/-! ## The Weierstrass factor -/

/-- The Weierstrass elementary factor `E_m`. -/
def weierstrassFactor (m : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (partialLogSum m z)

lemma weierstrassFactor_def (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = (1 - z) * exp (partialLogSum m z) := by
  simp [weierstrassFactor]


@[simp]
lemma weierstrassFactor_at_zero (m : ℕ) : weierstrassFactor m 0 = 1 := by
  simp [weierstrassFactor, partialLogSum_at_zero]


lemma weierstrassFactor_eq_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = 0 ↔ z = 1 := by
  constructor
  · intro hz
    rw [weierstrassFactor] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h2 (exp_ne_zero _)
  · rintro rfl
    simp [weierstrassFactor]

lemma weierstrassFactor_ne_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z ≠ 0 ↔ z ≠ 1 := by
  simpa [ne_eq] using (not_congr (weierstrassFactor_eq_zero_iff (m := m) (z := z)))

lemma weierstrassFactor_ne_zero_of_ne_one (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    weierstrassFactor m z ≠ 0 :=
  (weierstrassFactor_ne_zero_iff (m := m) (z := z)).2 hz



lemma differentiable_weierstrassFactor (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m z) := by
  simpa [weierstrassFactor] using!
    ((differentiable_const (c := (1 : ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (differentiable_partialLogSum m))







/-- The elementary factor `z ↦ E_m (z / a)` has a simple zero at `a`. -/
theorem analyticOrderAt_weierstrassFactor_div_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (fun z : ℂ => weierstrassFactor m (z / a)) a = (1 : ℕ∞) := by
  set F : ℂ → ℂ := fun z => weierstrassFactor m (z / a)
  have hF : AnalyticAt ℂ F a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hdiff : Differentiable ℂ F := (differentiable_weierstrassFactor m).comp hdiv
    exact Differentiable.analyticAt (f := F) hdiff a
  let g : ℂ → ℂ := fun z => (-a⁻¹) * Complex.exp (partialLogSum m (z / a))
  have hg : AnalyticAt ℂ g a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hpls : Differentiable ℂ (fun z : ℂ => partialLogSum m (z / a)) :=
      (differentiable_partialLogSum m).comp hdiv
    have hexp : Differentiable ℂ (fun z : ℂ => Complex.exp (partialLogSum m (z / a))) :=
      (Complex.differentiable_exp).comp hpls
    have hdiffg : Differentiable ℂ g := by
      simpa [g] using hexp.const_mul (-a⁻¹ : ℂ)
    exact Differentiable.analyticAt (f := g) hdiffg a
  have hg0 : g a ≠ 0 := by
    have hconst : (-a⁻¹ : ℂ) ≠ 0 := by simp [ha]
    have hexp0 : Complex.exp (partialLogSum m (a / a)) ≠ 0 :=
      Complex.exp_ne_zero (partialLogSum m (a / a))
    simpa [g] using mul_ne_zero hconst hexp0
  refine (hF.analyticOrderAt_eq_natCast (n := 1)).2 ?_
  refine ⟨g, hg, hg0, ?_⟩
  refine Filter.Eventually.of_forall ?_
  intro z
  have hlin : (1 - z / a) = (z - a) * (-a⁻¹) := by
    have h1 : (1 : ℂ) = a * a⁻¹ := by simp [ha]
    simp [div_eq_mul_inv, h1]
    ring
  simp only [F, g, pow_one, smul_eq_mul]
  rw [weierstrassFactor_def]
  simp [hlin, mul_assoc]


/-- For `‖z‖ < 1` and `z ≠ 1`, `E_m(z) = exp(-logTail_m(z))`. -/
lemma weierstrassFactor_eq_exp_neg_tail (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (hz1 : z ≠ 1) :
    weierstrassFactor m z = exp (-logTail m z) := by
  unfold weierstrassFactor
  have hz_ne_1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [← exp_log hz_ne_1, ← Complex.exp_add]
  have hsum : log (1 - z) + partialLogSum m z = -logTail m z := by
    have hdecomp := neg_log_one_sub_eq_partialLogSum_add_logTail hz m
    calc
      log (1 - z) + partialLogSum m z
          = log (1 - z) + (partialLogSum m z + logTail m z) - logTail m z := by ring
      _ = log (1 - z) + (-log (1 - z)) - logTail m z := by rw [hdecomp]
      _ = -logTail m z := by ring
  simp [hsum]

/-! ## Power bound -/

/-- For `‖z‖ ≤ 1 / 2`, `‖E_m(z) - 1‖ ≤ 4‖z‖^(m+1)`. -/
theorem weierstrassFactor_sub_one_pow_bound {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassFactor m z - 1‖ ≤ 4 * ‖z‖ ^ (m + 1) := by
  by_cases hm : m = 0
  · subst hm
    have hmain : ‖(1 - z) - 1‖ ≤ 4 * ‖z‖ ^ 1 := by
      have h : (1 - z) - 1 = -z := by ring
      calc
        ‖(1 - z) - 1‖ = ‖-z‖ := by simp [h]
        _ = ‖z‖ := norm_neg z
        _ = ‖z‖ ^ 1 := by simp
        _ ≤ 4 * ‖z‖ ^ 1 := by nlinarith [pow_nonneg (norm_nonneg z) 1]
    simpa [weierstrassFactor] using hmain
  · have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
    by_cases hz1 : z = 1
    · exfalso; rw [hz1] at hz; norm_num at hz
    have h_eq : weierstrassFactor m z = exp (-logTail m z) :=
      weierstrassFactor_eq_exp_neg_tail m hz_lt hz1
    rw [h_eq]
    have h_tail_bound := norm_logTail_le_two_mul_norm_pow hz_lt hz m
    have hw_le_one : ‖-logTail m z‖ ≤ 1 := by
      simp only [norm_neg]
      have : ‖logTail m z‖ ≤ 1 := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have h2 : 2 ≤ m + 1 := by
          exact Nat.succ_le_succ (Nat.succ_le_iff.2 hm_pos)
        have hpow : (‖z‖ ^ (m + 1)) ≤ (‖z‖ ^ 2) := by
          have hz1' : ‖z‖ ≤ 1 := by nlinarith [hz]
          have hz0' : 0 ≤ ‖z‖ := norm_nonneg z
          exact pow_le_pow_of_le_one hz0' hz1' h2
        have hmul : 2 * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ ^ 2 := by gcongr
        have hsq : 2 * ‖z‖ ^ 2 ≤ 1 := by
          have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
          have hz_sq : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz 2
          nlinarith
        exact (h_tail_bound.trans hmul).trans hsq
      linarith
    have h_exp_sub_one : ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖-logTail m z‖ :=
      Complex.norm_exp_sub_one_le hw_le_one
    simp only [norm_neg] at h_exp_sub_one
    calc
      ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖logTail m z‖ := h_exp_sub_one
      _ ≤ 2 * (2 * ‖z‖ ^ (m + 1)) := by gcongr
      _ = 4 * ‖z‖ ^ (m + 1) := by ring

/-!
## Lower bounds on `Real.log ‖weierstrassFactor m z‖`

Auxiliary inequalities for minimum-modulus / Cartan-type arguments in Hadamard factorization.
-/

lemma log_norm_weierstrassFactor_ge_log_norm_one_sub_sub (m : ℕ) (z : ℂ) :
    Real.log ‖1 - z‖ - ‖partialLogSum m z‖ ≤ Real.log ‖weierstrassFactor m z‖ := by
  by_cases hz1 : z = (1 : ℂ)
  · subst hz1
    simp [weierstrassFactor]
  set S : ℂ := partialLogSum m z
  have hS : weierstrassFactor m z = (1 - z) * Complex.exp S := by
    simp [weierstrassFactor, S]
  have hnorm_pos : 0 < ‖(1 : ℂ) - z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  have hlog :
      Real.log ‖weierstrassFactor m z‖ = Real.log ‖1 - z‖ + S.re := by
    have hne : ‖(1 : ℂ) - z‖ ≠ 0 := ne_of_gt hnorm_pos
    calc
      Real.log ‖weierstrassFactor m z‖
          = Real.log (‖(1 : ℂ) - z‖ * ‖Complex.exp S‖) := by
              simp [hS]
      _ = Real.log ‖(1 : ℂ) - z‖ + Real.log ‖Complex.exp S‖ := by
            simpa using (Real.log_mul hne (ne_of_gt (by simp)))
      _ = Real.log ‖(1 : ℂ) - z‖ + S.re := by
            simp [Complex.norm_exp, Real.log_exp]
      _ = Real.log ‖1 - z‖ + S.re := by simp [sub_eq_add_neg, add_comm]
  have hre : S.re ≥ -‖S‖ := Complex.neg_norm_le_re S
  have : Real.log ‖weierstrassFactor m z‖ ≥ Real.log ‖1 - z‖ - ‖S‖ := by
    linarith [hlog, hre]
  simpa [S] using this

lemma log_norm_weierstrassFactor_ge_neg_two_pow {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ (1 / 2 : ℝ)) :
    (-2 : ℝ) * ‖z‖ ^ (m + 1) ≤ Real.log ‖weierstrassFactor m z‖ := by
  have hz_lt : ‖z‖ < (1 : ℝ) := lt_of_le_of_lt hz (by norm_num)
  have hz1 : z ≠ (1 : ℂ) := by
    intro h
    have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by
      simpa [h] using hz
    norm_num at this
  have hEq : weierstrassFactor m z = Complex.exp (-logTail m z) :=
    weierstrassFactor_eq_exp_neg_tail m hz_lt hz1
  have hlog :
      Real.log ‖weierstrassFactor m z‖ = (-logTail m z).re := by
    simp [hEq, Complex.norm_exp, Real.log_exp]
  have hre : (-logTail m z).re ≥ -‖logTail m z‖ := by
    simpa [norm_neg] using Complex.neg_norm_le_re (-logTail m z)
  have htail := norm_logTail_le_two_mul_norm_pow hz_lt hz m
  have : (-logTail m z).re ≥ (-2 : ℝ) * ‖z‖ ^ (m + 1) := by
    calc
      (-logTail m z).re ≥ -‖logTail m z‖ := hre
      _ ≥ (-2 : ℝ) * ‖z‖ ^ (m + 1) := by
            nlinarith [htail]
  simpa [hlog, mul_assoc, mul_left_comm, mul_comm] using this


/-! ## Locally uniform convergence of products of scaled factors -/











end Complex

end
end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Canonical products

This file defines canonical products attached to a sequence `a : ℕ → ℂ`:

`canonicalProduct m a z := ∏' n, weierstrassFactor m (z / a n)`.

The convergence results specialize the locally uniform product API for scaled Weierstrass factors
developed in `Mathlib.Analysis.Complex.WeierstrassFactor`.
-/

@[expose] section

noncomputable section

open Filter Topology

namespace Complex









/-- Genus-one Weierstrass factors contribute the usual `1 / (z - a) + 1 / a` term to
the logarithmic derivative. -/
theorem logDeriv_weierstrassFactor_one_div {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w : ℂ => weierstrassFactor 1 (w / a)) z =
      1 / (z - a) + 1 / a := by
  have hE :
      (fun w : ℂ => weierstrassFactor 1 (w / a)) =
        fun w : ℂ => (1 - w / a) * exp (w / a) := by
    ext w
    simp [weierstrassFactor_def, partialLogSum_eq_sum]
  have hf : (1 - z / a) ≠ 0 := by
    intro hzero
    have hdiv : z / a = 1 := by
      exact (sub_eq_zero.mp hzero).symm
    exact hz ((div_eq_one_iff_eq ha).1 hdiv)
  rw [hE, show (fun w : ℂ => (1 - w / a) * exp (w / a)) =
      (fun w : ℂ => 1 - w / a) * fun w : ℂ => exp (w / a) from rfl,
    logDeriv_mul z hf (exp_ne_zero (z / a)) (by fun_prop) (by fun_prop)]
  have hleft : logDeriv (fun w : ℂ => 1 - w / a) z = 1 / (z - a) := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => 1 - w / a) z = -(1 / a) := by
      simp [one_div]
    rw [hderiv]
    have haz : -z + a ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr (Ne.symm hz)
    field_simp [ha, sub_ne_zero.mpr hz, haz]
    have haz' : a - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hza : z - a = -(a - z) := by ring
    rw [hza]
    field_simp [haz']
  have hright : logDeriv (fun w : ℂ => exp (w / a)) z = 1 / a := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => exp (w / a)) z =
        exp (z / a) * (1 / a) := by
      simp [one_div]
    rw [hderiv]
    field_simp [exp_ne_zero (z / a)]
  rw [hleft, hright]









end Complex

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Support of the divisor of a meromorphic function

This file contains topological properties of the support of `MeromorphicOn.divisor`.
In particular, the support is discrete, and in hereditarily Lindelöf spaces it is countable.
It is also locally finite within the domain, hence meets compact subsets of the domain in finitely
many points.

## Main results

* `MeromorphicOn.divisor_support_discrete`: the divisor support is discrete.
* `MeromorphicOn.divisor_support_countable`: in a hereditarily Lindelöf space, the support is
  countable.
* `MeromorphicOn.divisor_support_inter_compact_finite`: a compact set meets the support in finitely
  many points.
* `MeromorphicOn.exists_ball_inter_divisor_support_eq_singleton`: isolating balls around support
  points.
-/

@[expose] section

open Filter Topology Set

namespace MeromorphicOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-!
## Discreteness and countability of the divisor support
-/



/-!
## Finiteness of the divisor support on compact subsets of the domain
-/

lemma divisor_support_inter_compact_finite (f : 𝕜 → E) {U K : Set 𝕜}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite := by
  classical
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hloc :
      ∀ x ∈ K, ∃ V : Set 𝕜, V ∈ 𝓝 x ∧ Set.Finite (V ∩ D.support) := by
    intro x hxK
    rcases D.supportLocallyFiniteWithinDomain x (hKU hxK) with ⟨V, hV, hfin⟩
    exact ⟨V, hV, hfin⟩
  choose V hVnhds hVfin using hloc
  rcases hK.elim_nhds_subcover' (U := fun x hx => V x hx) (hU := fun x hx => hVnhds x hx) with
    ⟨t, ht⟩
  have hsub :
      K ∩ D.support ⊆ ⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support) := by
    intro y hy
    rcases hy with ⟨hyK, hyS⟩
    have hycov : y ∈ ⋃ x ∈ t, V (x : 𝕜) x.2 := ht hyK
    rcases Set.mem_iUnion.1 hycov with ⟨x, hycov'⟩
    rcases Set.mem_iUnion.1 hycov' with ⟨hxT, hyV⟩
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ?_⟩
    exact ⟨hxT, ⟨hyV, hyS⟩⟩
  have hfinU : Set.Finite (⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support)) := by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (hVfin (x : 𝕜) x.2)
  exact hfinU.subset hsub

/-!
## Local singleton balls and enumerations of the divisor support
-/




end MeromorphicOn

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Indexing zeros via the divisor

This file defines index types that enumerate zeros of a meromorphic function (with multiplicity)
using `MeromorphicOn.divisor`.

The main use is in Hadamard/Weierstrass factorization, where these indices are used to build
canonical products.

## Main definitions

* `Complex.Hadamard.divisorZeroIndex`, `Complex.Hadamard.divisorZeroIndex₀`: index types for zeros
  with multiplicity.
* `Complex.Hadamard.divisorCanonicalProduct`: the canonical product indexed by `divisorZeroIndex₀`.
-/

@[expose] section


open Set

namespace Complex.Hadamard

/-!
## Index types
-/

/-- Index type enumerating zeros (with multiplicity) via the divisor. -/
def divisorZeroIndex (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f U z))

/-- The nonzero part of `divisorZeroIndex`. -/
abbrev divisorZeroIndex₀ (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  {p : divisorZeroIndex f U // p.1 ≠ 0}

/-- The underlying point of a (nonzero) divisor index. -/
abbrev divisorZeroIndex₀_val {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) : ℂ :=
  p.1.1

@[simp]
lemma divisorZeroIndex₀_val_ne_zero {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) :
    divisorZeroIndex₀_val p ≠ 0 := p.2

/-- A (nonzero) divisor index has nonzero multiplicity at its underlying point. -/
@[simp]
lemma divisorZeroIndex₀_val_mem_divisor_support {f : ℂ → ℂ} {U : Set ℂ}
    (p : divisorZeroIndex₀ f U) :
    MeromorphicOn.divisor f U (divisorZeroIndex₀_val p) ≠ 0 := by
  have hn :
      Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) ≠ 0 := by
    intro h0
    have q0 : Fin 0 := by
      simpa [divisorZeroIndex₀_val, h0] using p.1.2
    exact Fin.elim0 q0
  intro hdiv
  have : Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) = 0 := by
    simp [hdiv]
  exact hn this



/-- The canonical product attached to the (nonzero) divisor of `f` on `U`. -/
noncomputable def divisorCanonicalProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f U, weierstrassFactor m (z / divisorZeroIndex₀_val p)



@[simp]
lemma divisorCanonicalProduct_zero (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) :
    divisorCanonicalProduct m f U 0 = 1 := by
  simp [divisorCanonicalProduct]


end Complex.Hadamard

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Locally uniform limits and bounded multiplication

Uniform convergence on a set is preserved under multiplication by a function that is bounded
on that set.  This is a basic estimate for locally uniform products.
-/

@[expose] section

namespace Complex

section UniformMul

/-- On `K`, uniform convergence is preserved when multiplying on the left by a bounded function. -/
theorem _root_.TendstoUniformlyOn.mul_left_bounded {ι : Type*} {p : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {h : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f p K) (hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C) :
    TendstoUniformlyOn (fun n z => h z * F n z) (fun z => h z * f z) p K := by
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨ε, hεpos, hεu⟩
  rcases hh with ⟨C, hC⟩
  set C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hC' : ∀ z ∈ K, ‖h z‖ ≤ C' := fun z hz => le_trans (hC z hz) (le_max_left _ _)
  have hv : {p : ℂ × ℂ | dist p.1 p.2 < ε / C'} ∈ uniformity ℂ :=
    Metric.mem_uniformity_dist.2 ⟨ε / C', div_pos hεpos hC'pos, fun _ _ hab => hab⟩
  have hF' : ∀ᶠ n in p, ∀ z : ℂ, z ∈ K → dist (f z) (F n z) < ε / C' := hF _ hv
  filter_upwards [hF'] with n hn z hzK
  have hn' : ‖f z - F n z‖ < ε / C' := by simpa [dist_eq_norm] using hn z hzK
  have hle : ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ :=
    mul_le_mul_of_nonneg_right (hC' z hzK) (norm_nonneg _)
  have hlt : C' * ‖f z - F n z‖ < C' * (ε / C') := mul_lt_mul_of_pos_left hn' hC'pos
  have hnorm :
      ‖h z * f z - h z * F n z‖ = ‖h z‖ * ‖f z - F n z‖ := by
    calc
      ‖h z * f z - h z * F n z‖ = ‖h z * (f z - F n z)‖ := by simp [mul_sub]
      _ = ‖h z‖ * ‖f z - F n z‖ := by simp
  have hdist : dist (h z * f z) (h z * F n z) < ε := by
    rw [dist_eq_norm, hnorm]
    have hlt' : ‖h z‖ * ‖f z - F n z‖ < ε := by
      calc
        ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ := hle
        _ < C' * (ε / C') := hlt
        _ = ε := by field_simp [hC'pos.ne']
    exact hlt'
  exact hεu hdist

end UniformMul

end Complex

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Convergence and holomorphy of divisor-indexed canonical products

This file proves uniform convergence on compacts, locally uniform convergence, holomorphy, and the
genus-one logarithmic-derivative identity for the divisor-indexed canonical product
`Complex.Hadamard.divisorCanonicalProduct`, under the standard summability hypothesis.

It also provides finiteness lemmas for subsets of the divisor index type cut out by a norm bound.
-/

@[expose] section

open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set

namespace Complex.Hadamard

/-!
## Finiteness of “small” divisor indices
-/

lemma finite_divisorZeroIndex₀_subtype_norm_le {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} := by
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hK : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall _ _
  have hpts0 : ((Metric.closedBall (0 : ℂ) B) ∩ D.support).Finite :=
    MeromorphicOn.divisor_support_inter_compact_finite (f := f) (U := U)
      (K := Metric.closedBall (0 : ℂ) B) hK hBU
  set pts : Set ℂ := ((Metric.closedBall (0 : ℂ) B) ∩ D.support) \ {0}
  have hpts : pts.Finite := hpts0.sdiff
  let : Fintype pts := hpts.fintype
  let T : Type := Σ z : pts, Fin (Int.toNat (D z.1))
  have : Finite T := by infer_instance
  let F :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} → T := fun p =>
    ⟨⟨divisorZeroIndex₀_val p.1, by
        have hball : divisorZeroIndex₀_val p.1 ∈ Metric.closedBall (0 : ℂ) B := by
          simpa [Metric.mem_closedBall, dist_zero_right] using p.2
        have hsupport : divisorZeroIndex₀_val p.1 ∈ D.support := by
          have hne_toNat :
              Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1)) ≠ 0 := by
            intro h0
            have hpfin :
                Fin (Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1))) := by
              simpa [D] using p.1.1.2
            have : Fin 0 := by simpa [h0] using hpfin
            exact Fin.elim0 this
          have hne_D : D (divisorZeroIndex₀_val p.1) ≠ 0 := by
            intro hD0
            apply hne_toNat
            simp [D, hD0]
          simp [D, Function.locallyFinsuppWithin.support, Function.support]
        have hne0 : divisorZeroIndex₀_val p.1 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
        exact ⟨⟨hball, hsupport⟩, by simp [Set.mem_singleton_iff]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  have h' := (Sigma.mk.inj_iff.1 hpq)
  have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2

lemma divisorZeroIndex₀_norm_le_finite {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    ({p : divisorZeroIndex₀ f U | ‖divisorZeroIndex₀_val p‖ ≤ B} : Set _).Finite := by
  let s : Set (divisorZeroIndex₀ f U) := {p | ‖divisorZeroIndex₀_val p‖ ≤ B}
  have : Finite (↥s) :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) B hBU
  exact Set.toFinite s

/-!
## Uniform convergence on compact sets
-/

lemma norm_div_le_half_of_norm_le_of_two_mul_lt {z a : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (ha : (2 * R : ℝ) < ‖a‖) :
    ‖z / a‖ ≤ (1 / 2 : ℝ) := by
  have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hR]
  have hinv : ‖a‖⁻¹ < (2 * R)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt h2R_pos ha
  have hmul_le : ‖z‖ * ‖a‖⁻¹ ≤ R * ‖a‖⁻¹ :=
    mul_le_mul_of_nonneg_right hz (inv_nonneg.2 (norm_nonneg a))
  have hmul_lt : R * ‖a‖⁻¹ < R * (2 * R)⁻¹ :=
    mul_lt_mul_of_pos_left hinv hR
  have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
    have hRne : (R : ℝ) ≠ 0 := hR.ne'
    rw [show R * (2 * R)⁻¹ = R / (2 * R) by simp [div_eq_mul_inv]]
    field_simp [hRne]
  have hnorm : ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := by
    simp [div_eq_mul_inv]
  exact le_of_lt <| by
    calc
      ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := hnorm
      _ ≤ R * ‖a‖⁻¹ := hmul_le
      _ < R * (2 * R)⁻¹ := hmul_lt
      _ = (1 / 2 : ℝ) := hRhalf

/-- The genus-one logarithmic-derivative zero terms are summable away from the zero set whenever
the genus-one divisor product is summable. -/
theorem summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hzle : ‖z‖ ≤ R := le_max_left _ _
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (2 * R) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ))
  have hu : Summable u := h_sum.mul_left (2 * R)
  refine hu.of_norm_bounded_eventually ?_
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
          2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite
        (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  filter_upwards [h_big] with p hp
  let a : ℂ := divisorZeroIndex₀_val p
  have ha0 : a ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hza0 : z - a ≠ 0 := sub_ne_zero.mpr (hz p)
  have hterm : 1 / (z - a) + 1 / a = z / (a * (z - a)) := by
    field_simp [ha0, hza0]
    ring
  have htri : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have hraw : ‖a‖ ≤ ‖z‖ + ‖a - z‖ := by
      have h := norm_add_le z (a - z)
      simpa [a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    simpa [norm_sub_rev] using hraw
  have hza_lower : ‖a‖ / 2 ≤ ‖z - a‖ := by
    nlinarith [htri, hzle, hp]
  have hnorm : ‖1 / (z - a) + 1 / a‖ ≤ (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by
    rw [hterm, norm_div, norm_mul]
    have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hza_norm_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr hza0
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z - a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              field_simp [ha_norm_pos.ne', hza_norm_pos.ne']
      _ ≤ R * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              gcongr
      _ ≤ R * ‖a‖⁻¹ * (2 * ‖a‖⁻¹) := by
              gcongr
              have hhalf_pos : 0 < ‖a‖ / 2 := by positivity
              have hinv : ‖z - a‖⁻¹ ≤ (‖a‖ / 2)⁻¹ := by
                simpa [one_div] using one_div_le_one_div_of_le hhalf_pos hza_lower
              have hhalf_inv : (‖a‖ / 2)⁻¹ = 2 * ‖a‖⁻¹ := by field_simp [ha_norm_pos.ne']
              simpa [hhalf_inv] using hinv
      _ = (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by ring
  simpa [u, a] using hnorm

theorem hasProdUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ)) K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
            Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    have hzle : ‖z‖ ≤ R := hnormK z hzK
    have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      exact norm_div_le_half_of_norm_le_of_two_mul_lt hRpos hzle hp
    have hE :
        ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
      gcongr
    dsimp [g, u]
    nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
      (differentiable_weierstrassFactor m).continuous
    have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
      simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
    have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
      hcontE.comp hdiv
    simpa only [g] using hcont.continuousOn.fun_sub continuous_const.continuousOn
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  simpa [g, divisorCanonicalProduct, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using! hprod

/-!
## Entire-ness (holomorphy) of the divisor-indexed canonical product
-/

theorem hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (g := divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (s := (Set.univ : Set ℂ)) isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) (K := K) hK h_sum)

theorem differentiableOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn] using
      (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum)
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    have hdiff :
        Differentiable ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
      let F : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
        fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      have hF' : ∀ p ∈ s, Differentiable ℂ (F p) := by
        intro p hp
        have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
          have : Differentiable ℂ (fun z : ℂ => z * ((divisorZeroIndex₀_val p)⁻¹)) :=
            (differentiable_id : Differentiable ℂ (fun z : ℂ => z)).mul_const
              ((divisorZeroIndex₀_val p)⁻¹)
          simp [div_eq_mul_inv]
        exact (differentiable_weierstrassFactor m).comp hdiv
      simpa [F] using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := F) (u := s) hF')
    simpa using hdiff.differentiableOn
  have : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ

/-- Pointwise differentiability of the divisor-indexed canonical product under the standard
summability hypothesis. -/
theorem differentiableAt_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    DifferentiableAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
  ((differentiableOn_divisorCanonicalProduct_univ m f h_sum) z (by simp)).differentiableAt
    (by simp)

/-!
## Logarithmic derivative of the genus-one divisor product
-/

/-- The logarithmic derivative of a genus-one divisor canonical product is the expected sum of
zero terms.  The logarithmic-derivative term summability is derived from the genus-one divisor
summability and the assumption that the evaluation point is not one of the indexed zeros. -/
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p)
    (hprod_ne : divisorCanonicalProduct 1 f (Set.univ : Set ℂ) z ≠ 0) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p w => weierstrassFactor 1 (w / divisorZeroIndex₀_val p)
  have hf : ∀ p, Φ p z ≠ 0 := by
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    refine weierstrassFactor_ne_zero_of_ne_one 1 ?_
    intro h
    exact hz p ((div_eq_one_iff_eq hp0).1 h)
  have hd : ∀ p, DifferentiableOn ℂ (Φ p) (Set.univ : Set ℂ) := by
    intro p
    have hdiv : Differentiable ℂ (fun w : ℂ => w / divisorZeroIndex₀_val p) := by
      have : Differentiable ℂ (fun w : ℂ => w * ((divisorZeroIndex₀_val p)⁻¹)) :=
        (differentiable_id : Differentiable ℂ (fun w : ℂ => w)).mul_const
          ((divisorZeroIndex₀_val p)⁻¹)
      simp [div_eq_mul_inv]
    exact ((differentiable_weierstrassFactor 1).comp hdiv).differentiableOn
  have hm' : Summable fun p => logDeriv (Φ p) z := by
    have hm :
        Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
      summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq h_sum hz
    refine hm.congr ?_
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    simpa [Φ] using
      (Complex.logDeriv_weierstrassFactor_one_div
        (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)).symm
  have htend : MultipliableLocallyUniformlyOn Φ (Set.univ : Set ℂ) := by
    have hprod := hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
      (m := 1) (f := f) h_sum
    simpa [Φ, divisorCanonicalProduct] using hprod.multipliableLocallyUniformlyOn
  have hnez : (∏' p, Φ p z) ≠ 0 := by
    simpa [Φ, divisorCanonicalProduct] using hprod_ne
  have hlog : logDeriv (∏' p, Φ p ·) z = ∑' p, logDeriv (Φ p) z :=
    logDeriv_tprod_eq_tsum (s := (Set.univ : Set ℂ)) isOpen_univ (by simp)
      hf hd hm' htend hnez
  calc
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z
        = ∑' p, logDeriv (Φ p) z := by
          simpa [Φ, divisorCanonicalProduct] using! hlog
    _ = ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
          refine tsum_congr fun p => ?_
          have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
          simpa [Φ] using
            Complex.logDeriv_weierstrassFactor_one_div
              (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)

end Complex.Hadamard

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Local nonvanishing for divisor-indexed Weierstrass factors

This file provides local nonvanishing statements for the factors
`weierstrassFactor m (z / a)` indexed by `divisorZeroIndex₀`, on punctured balls that isolate a
single divisor-support point.
-/

@[expose] section

open Set

namespace Complex.Hadamard




end Complex.Hadamard

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Fibers of the divisor index type

This file studies the fiber `{p : divisorZeroIndex₀ f univ | divisorZeroIndex₀_val p = z₀}`.
It provides a canonical `Finset` for this fiber and identifies its cardinality with the divisor
multiplicity and (for holomorphic functions) with `analyticOrderNatAt`.
-/

@[expose] section

noncomputable section

open Set
open scoped Topology BigOperators

namespace Complex.Hadamard

/-!
## Divisor values vs analytic order (holomorphic functions)
-/

lemma divisor_univ_eq_analyticOrderNatAt_int {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    MeromorphicOn.divisor f (Set.univ : Set ℂ) z = (analyticOrderNatAt f z : ℤ) := by
  have hmero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro w hw
    exact (Differentiable.analyticAt (f := f) hf w).meromorphicAt
  simp only
    [MeromorphicOn.divisor_apply hmero (by simp : z ∈ (Set.univ : Set ℂ)), analyticOrderNatAt]
  have han : AnalyticAt ℂ f z := Differentiable.analyticAt (f := f) hf z
  cases h : analyticOrderAt f z with
  | top =>
      simp [han.meromorphicOrderAt_eq, h]
  | coe n =>
      simp [han.meromorphicOrderAt_eq, h]

/-!
## The multiplicity fiber is finite and has the expected cardinality
-/

theorem divisorZeroIndex₀_fiber_finite (f : ℂ → ℂ) (z₀ : ℂ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} :
      Set _).Finite := by
  have hsub :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} : Set _)
        ⊆ ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
          Set _) := by
    intro p hp
    have : divisorZeroIndex₀_val p = z₀ := hp
    simp [this]
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
        Set _).Finite := by
    have : Metric.closedBall (0 : ℂ) ‖z₀‖ ⊆ (Set.univ : Set ℂ) := by simp
    simpa using (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
      (B := ‖z₀‖) this)
  exact hfin.subset hsub

/-- The finite fiber over `z₀` in the divisor-index type `divisorZeroIndex₀`. -/
def divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ) :
    Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
  (divisorZeroIndex₀_fiber_finite (f := f) z₀).toFinset

@[simp]
lemma mem_divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p = z₀ := by
  simp [divisorZeroIndex₀_fiberFinset]

theorem eventually_atTop_subset_fiberFinset
    (f : ℂ → ℂ) (z₀ : ℂ) :
    ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s := by
  refine (Filter.eventually_atTop.2 ?_)
  refine ⟨divisorZeroIndex₀_fiberFinset (f := f) z₀, ?_⟩
  intro s hs
  exact hs

lemma divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
      Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) := by
  let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | divisorZeroIndex₀_val p = z₀}
  have hS : S.Finite := divisorZeroIndex₀_fiber_finite (f := f) z₀
  set n : ℕ := Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀)
  have hcard : Nat.card S = n := by
    classical
    have : Fintype S := hS.fintype
    -- `S` is the fiber over `z₀`, hence equivalent to `Fin (Int.toNat (divisor z₀))`.
    let e : S ≃ Fin n :=
      { toFun := by
          intro x
          rcases x with ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          simpa [n] using q
        invFun := by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩, hz₀⟩, ?_⟩
          · simpa [n] using q
          · simp [S, divisorZeroIndex₀_val]
        left_inv := by
          rintro ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          (ext; rfl)
        right_inv := by
          intro q
          rfl }
    have h := Nat.card_congr (α := S) (β := Fin n) e
    simpa using (h.trans (by simp))
  have hSncard : S.ncard = n := by
    simpa [Nat.card_coe_set_eq] using hcard
  have hto : hS.toFinset = divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    rfl
  have htoFinset : S.ncard = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    have h' : S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
    simpa [hto] using h'
  exact htoFinset.symm.trans hSncard

lemma divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ := by
  have hdiv :
      MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀ = (analyticOrderNatAt f z₀ : ℤ) :=
    divisor_univ_eq_analyticOrderNatAt_int (f := f) hf z₀
  have htoNat : Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) =
    analyticOrderNatAt f z₀ := by
    simp [hdiv]
  exact (divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f := f) (z₀ := z₀) hz₀).trans htoNat



lemma not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne
    {f : ℂ → ℂ} (z₀ : ℂ) (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p ≠ z₀ := by
  simp [mem_divisorZeroIndex₀_fiberFinset]



end Complex.Hadamard

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Fiber/complement splitting for divisor-indexed partial products

This file defines finitary “partial products” of Weierstrass factors indexed by the divisor, and
develops the corresponding fiber/complement splitting. It also defines the complement canonical
product (replacing fiber factors by `1`) and proves its convergence/holomorphy properties.
-/

@[expose] section

open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set

namespace Complex.Hadamard

/-!
## Complement factors

For a fixed point `z₀`, the complement factor agrees with the usual Weierstrass factor away from
the fiber over `z₀`, and is `1` on that fiber.
-/

/-- The factor used in complement products. -/
noncomputable def divisorComplementFactor
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ then (1 : ℂ)
    else weierstrassFactor m (z / divisorZeroIndex₀_val p)

@[simp]
theorem divisorComplementFactor_eq_one_of_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z = 1 := by
  classical
  simp [divisorComplementFactor, hp]

@[simp]
theorem divisorComplementFactor_eq_weierstrassFactor_of_not_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z =
      weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  simp [divisorComplementFactor, hp]

lemma divisorComplementFactor_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) :
    divisorComplementFactor m f z₀ p z =
      if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  by_cases h : divisorZeroIndex₀_val p = z₀
  · have hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      simpa [mem_divisorZeroIndex₀_fiberFinset] using h
    simp [divisorComplementFactor_eq_one_of_mem, hp, h]
  · have hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      intro hmem
      exact h ((mem_divisorZeroIndex₀_fiberFinset f z₀ p).1 hmem)
    simp [divisorComplementFactor_eq_weierstrassFactor_of_not_mem, hp, h]

/-!
## Partial products as a named function

These finite products are the approximants to the divisor-indexed canonical product.
-/

/-- Finite partial product of Weierstrass factors indexed by a finset of divisor indices. -/
noncomputable def divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)


theorem differentiable_weierstrassFactor_divisorZeroIndex₀ (m : ℕ) {f : ℂ → ℂ}
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
  have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
    simp [div_eq_mul_inv]
  exact (differentiable_weierstrassFactor m).comp hdiv

theorem differentiable_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorPartialProduct m f s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  simpa [divisorPartialProduct, Φ] using!
    (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)

theorem analyticAt_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    AnalyticAt ℂ (divisorPartialProduct m f s) z₀ :=
  (differentiable_divisorPartialProduct m f s).analyticAt z₀

/-!
## Splitting finite partial products into fiber vs complement

This is the finitary “fiber × complement” split.
-/

/-- The partial product over indices *not* in the fiber over `z₀`. -/
noncomputable def divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, divisorComplementFactor m f z₀ p z

@[simp]
lemma divisorComplementPartialProduct_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) :
    divisorComplementPartialProduct m f z₀ s z =
      ∏ p ∈ s, if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
        else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  simp [divisorComplementPartialProduct, divisorComplementFactor,
    mem_divisorZeroIndex₀_fiberFinset]

theorem differentiable_divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorComplementPartialProduct m f z₀ s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => divisorComplementFactor m f z₀ p z
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hΦp : Φ p = fun _ => (1 : ℂ) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_one_of_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_const (1 : ℂ)
    · have hΦp : Φ p = fun z => weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_weierstrassFactor_of_not_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  have hEq : (fun z : ℂ => ∏ p ∈ s, Φ p z) =
      divisorComplementPartialProduct m f z₀ s := by
    ext z
    simp [Φ, divisorComplementPartialProduct]
  have : Differentiable ℂ (fun z : ℂ => ∏ p ∈ s, Φ p z) := by
    simpa using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
  simpa [hEq] using this

/-!
## Complement canonical product (fiber factors removed)

For a fixed point `z₀`, one often wants to split the infinite product into a finite “fiber part”
(`val = z₀`, accounting for the multiplicity) and an infinite “complement part” (all other indices).

The complement product is written as a total product by inserting the neutral element `1` on the
fiber indices.
-/

/-- The infinite product over indices *not* in the fiber over `z₀` (the “complement” canonical
product). -/
noncomputable def divisorComplementCanonicalProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), divisorComplementFactor m f z₀ p z

/-!
## Convergence/holomorphy of the complement canonical product

This is the same M-test argument as for `divisorCanonicalProduct`, but with finitely many factors
replaced by `1`. We keep the same summability hypothesis.
-/

theorem hasProdUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z) (divisorComplementCanonicalProduct m f z₀)
      K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z =>
    divisorComplementFactor m f z₀ p z
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z => term p z - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
          Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      have hu0 : 0 ≤ u p := by
        dsimp [u]
        refine mul_nonneg ?_ ?_
        · nlinarith [pow_nonneg (show 0 ≤ R from le_of_lt hRpos) (m + 1)]
        · exact pow_nonneg (inv_nonneg.2 (norm_nonneg _)) (m + 1)
      simp [g, term, divisorComplementFactor, hval, hu0, sub_eq_add_neg]
    · have hzle : ‖z‖ ≤ R := hnormK z hzK
      have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
        have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
        have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
          simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
        have hmul_le : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          refine mul_le_mul_of_nonneg_right hzle ?_
          exact inv_nonneg.2 (norm_nonneg _)
        have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          mul_lt_mul_of_pos_left hinv hRpos
        have hlt : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          lt_of_le_of_lt hmul_le hmul_lt
        have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
          have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
          have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
          rw [this]
          field_simp [hRne]
        have hnorm : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        have hzlt : ‖z / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
          calc
            ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
            _ < R * (2 * R)⁻¹ := hlt
            _ = (1 / 2 : ℝ) := hRhalf
        exact le_of_lt hzlt
      have hE : ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
            4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
        weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
      have hz_pow : ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
            (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        rw [this]
        have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
            ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
          simp [mul_pow]
        rw [this]
        have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
        gcongr
      dsimp [g, term, u]
      simp [divisorComplementFactor, hpF] at *
      nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      simpa [g, term, divisorComplementFactor, hval, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using
        (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) K)
    · have hvalne : divisorZeroIndex₀_val p ≠ z₀ :=
        (not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne (f := f) z₀ p).1 hpF
      have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
        (differentiable_weierstrassFactor m).continuous
      have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
        simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
      have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
        hcontE.comp hdiv
      have : ContinuousOn (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1) K :=
        (hcont.continuousOn.sub continuous_const.continuousOn)
      simpa [g, term, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset, hvalne] using this
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  have hterm :
      HasProdUniformlyOn (fun p z ↦ term p z) (fun z ↦ ∏' p, term p z) K := by
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hprod
  refine hterm.congr_right ?_
  intro z hz
  simp [term, divisorComplementCanonicalProduct, divisorComplementFactor]

theorem hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z)
      (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => divisorComplementFactor m f z₀ p z)
      (g := divisorComplementCanonicalProduct m f z₀) (s := (Set.univ : Set ℂ))
      isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀)
      (K := K) hK h_sum)

theorem tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
        divisorComplementPartialProduct m f z₀ s)
      (divisorComplementCanonicalProduct m f z₀)
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          divisorComplementFactor m f z₀ p z)
        (divisorComplementCanonicalProduct m f z₀)
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have h :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s,
            if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
            else weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset]
      using hprod
  refine h.congr (G := fun s z => divisorComplementPartialProduct m f z₀ s z) ?_
  intro s z hz
  simp [divisorComplementPartialProduct_def]

theorem differentiableOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ (divisorComplementPartialProduct m f z₀ s) (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    exact (differentiable_divisorComplementPartialProduct m f z₀ s).differentiableOn
  have : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ

lemma divisorPartialProduct_eq_fiber_mul_complement_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ z : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    divisorPartialProduct m f s z =
      divisorPartialProduct m f (divisorZeroIndex₀_fiberFinset (f := f) z₀) z *
        divisorComplementPartialProduct m f z₀ s z := by
  classical -- needed
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  let P : divisorZeroIndex₀ f (Set.univ : Set ℂ) → Prop := fun p => p ∈ fiber
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hfilter : s.filter P = fiber := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨hs hp, hp⟩
  have hsplit :
      (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) = ∏ p ∈ s, term p := by
    simpa [term] using
      (Finset.prod_filter_mul_prod_filter_not (s := s) (p := P) (f := term))
  have hP : (∏ p ∈ s with P p, term p) = divisorPartialProduct m f fiber z := by
    have hg : ∀ x ∈ s \ fiber, (if x ∈ fiber then term x else (1 : ℂ)) = 1 := by
      intro x hx
      have hxnot : x ∉ fiber := (Finset.mem_sdiff.mp hx).2
      simp [hxnot]
    have hfg :
        ∀ x ∈ fiber, term x = (if x ∈ fiber then term x else (1 : ℂ)) := by
      intro x hx
      simp [hx]
    have hsub := (Finset.prod_subset_one_on_sdiff (s₁ := fiber) (s₂ := s)
        (f := term) (g := fun x => if x ∈ fiber then term x else (1 : ℂ)) hs hg hfg)
    simpa [divisorPartialProduct, term, P, fiber, Finset.prod_filter] using hsub.symm
  have hnotP : (∏ p ∈ s with ¬ P p, term p) = divisorComplementPartialProduct m f z₀ s z := by
    simp [divisorComplementPartialProduct, divisorComplementFactor, term, P, fiber,
      Finset.prod_filter, mem_divisorZeroIndex₀_fiberFinset]
  have hsplit' : ∏ p ∈ s, term p = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) :=
    hsplit.symm
  calc
    divisorPartialProduct m f s z
        = ∏ p ∈ s, term p := by simp [divisorPartialProduct, term]
    _ = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) := hsplit'
    _ = divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simp [hP, hnotP, fiber]



end Complex.Hadamard

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Local factorization of finite divisor-indexed products

This file packages the finite-order computation for partial products of Weierstrass factors indexed
by `divisorZeroIndex₀`, and deduces a local factorization at a point `z₀` once the finset contains
the full fiber over `z₀`.
-/

@[expose] section

noncomputable section

open Complex Filter Function Finset Topology
open scoped Topology BigOperators
open Set

namespace Complex.Hadamard

/-!
## Finite product multiplicity at a point

For a finite product of elementary factors indexed by divisor-indices, the analytic order at `z₀`
equals the number of indices whose value is exactly `z₀`.
-/

theorem analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
    (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    analyticOrderAt (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((s.filter (fun p => divisorZeroIndex₀_val p = z₀)).card : ℕ∞) := by
  classical -- needed
  refine Finset.induction_on s ?base ?step
  · simp [analyticOrderAt_eq_zero]
  · intro p s hp hs
    by_cases hEq : divisorZeroIndex₀_val p = z₀
    · have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
      have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card + 1 := by
        simp [hEq, hp, Finset.filter_insert]
      have hfac : analyticOrderAt fac z₀ = (1 : ℕ∞) := by
        simpa [fac, hEq] using
          (analyticOrderAt_weierstrassFactor_div_self (m := m) (a := divisorZeroIndex₀_val p) hp0)
      have hrest : analyticOrderAt rest z₀ = ((s.filter
          (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
        simpa [rest] using hs
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
            (z / divisorZeroIndex₀_val q)) z₀ = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := hmul
        _ = (1 : ℕ∞) + ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hfac, hrest]
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hcard, Nat.add_comm]
    · have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have hfac0 : analyticOrderAt (fun z : ℂ => weierstrassFactor m
          (z / divisorZeroIndex₀_val p)) z₀ = 0 := by
        have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
        have hval : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
          have : (z₀ / divisorZeroIndex₀_val p) ≠ 1 := by
            intro h1
            have : z₀ = divisorZeroIndex₀_val p := by
              have : z₀ = (z₀ / divisorZeroIndex₀_val p) * (divisorZeroIndex₀_val p) := by
                simp [div_eq_mul_inv]
              simpa [h1, div_eq_mul_inv, hp0] using this
            exact hEq (this.symm)
          exact (weierstrassFactor_ne_zero_iff m (z₀ / divisorZeroIndex₀_val p)).2 this
        simpa using (han_fac.analyticOrderAt_eq_zero).2 (by simpa using hval)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card := by
        simp [hEq, Finset.filter_insert]
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
        (z / divisorZeroIndex₀_val q)) z₀
            = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt rest z₀ := by
              calc
                analyticOrderAt (fac * rest) z₀ = analyticOrderAt fac z₀ +
                    analyticOrderAt rest z₀ := hmul
                _ = analyticOrderAt rest z₀ := by
                      have hfac0' : analyticOrderAt fac z₀ = 0 := by
                        simpa [fac] using hfac0
                      simp [hfac0']
        _ = ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa [rest] using hs
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard.symm


theorem analyticOrderAt_partialProduct_eq_fiberCard_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    analyticOrderAt
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  have h :=
    analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
      (m := m) (f := f) (s := s) (z₀ := z₀)
  have hfilter :
      s.filter (fun p => divisorZeroIndex₀_val p = z₀) =
        divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    ext p
    constructor
    · intro hp'
      have hpv : divisorZeroIndex₀_val p = z₀ := (Finset.mem_filter.mp hp').2
      simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv
    · intro hp_fiber
      have hpv : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hp_fiber
      have hps : p ∈ s := hs (by simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv)
      exact Finset.mem_filter.2 ⟨hps, hpv⟩
  simpa [hfilter] using h

theorem exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          =ᶠ[𝓝 z₀]
          fun z : ℂ => (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card • g z := by
  let F : ℂ → ℂ := fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hF_ana : AnalyticAt ℂ F z₀ := by
    simpa [F, divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
  have hOrder :
      analyticOrderAt F z₀ =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simpa [F] using
      (analyticOrderAt_partialProduct_eq_fiberCard_of_subset (m := m)
      (f := f) (z₀ := z₀) (s := s) hs)
  refine (hF_ana.analyticOrderAt_eq_natCast (n := (divisorZeroIndex₀_fiberFinset
    (f := f) z₀).card)).1 ?_
  simp [hOrder]

end Complex.Hadamard

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Quotient convergence for divisor-indexed canonical products

This file develops the convergence of quotients of finite partial products and of the
divisor-indexed canonical product by powers `(z - z₀)^k` away from `z₀`. It also proves the key
local identity on a punctured ball used later in removable-singularity arguments.
-/

@[expose] section

open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set

namespace Complex.Hadamard

theorem tendstoLocallyUniformlyOn_divisorPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  simpa [HasProdLocallyUniformlyOn, divisorPartialProduct] using! hprod

/-!
## Quotient convergence on compacts avoiding `z₀`

If `K` is compact and avoids `z₀`, then multiplying by `((z - z₀)^k)⁻¹` preserves uniform
convergence on `K`. -/

theorem tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) {K : Set ℂ} (hK : IsCompact K) (hKz : ∀ z ∈ K, z ≠ z₀) :
    TendstoUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      K := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_divisorPartialProduct_univ (m := m) (f := f) h_sum).mono
      (by intro z hz; simp)
  have hunif :
      TendstoUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 hloc
  let h : ℂ → ℂ := fun z => ((z - z₀) ^ k)⁻¹
  have hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C := by
    have hcont : ContinuousOn h K := by
      have hpow : ContinuousOn (fun z : ℂ => (z - z₀) ^ k) K := by
        fun_prop
      refine hpow.inv₀ ?_
      intro z hz
      have hz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr (hKz z hz)
      exact pow_ne_zero k hz0
    have hKimg : IsCompact (h '' K) := hK.image_of_continuousOn hcont
    rcases (isBounded_iff_forall_norm_le.1 hKimg.isBounded) with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC (h z) ⟨z, hz, rfl⟩
  have hunif' :=
    (TendstoUniformlyOn.mul_left_bounded (p := (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f
    (Set.univ : Set ℂ)))))
        (K := K)
        (F := fun s z => divisorPartialProduct m f s z)
        (f := fun z => divisorCanonicalProduct m f (Set.univ : Set ℂ) z)
        (h := h)
        hunif hh)
  simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hunif'

/-!
## Quotient locally uniform convergence on the punctured plane `ℂ \ {z₀}`
-/

theorem tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z
      simp
    simp [hset]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).2 ?_
  intro K hKsub hK
  have hKz : ∀ z ∈ K, z ≠ z₀ := by
    intro z hzK
    have : z ∈ (Set.univ : Set ℂ) \ {z₀} := hKsub hzK
    exact by simpa [Set.mem_sdiff, Set.mem_singleton_iff] using this.2
  exact tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m := m) (f := f) h_sum (z₀ := z₀) (k := k) (hK := hK) hKz

/-!
## Passing the fiber/complement factorization to the infinite product (punctured neighborhood)

This is the local factorization used for removability: near `z₀`, the quotient
`divisorCanonicalProduct / (z - z₀)^k` agrees (on a punctured ball) with the product of
`divisorComplementCanonicalProduct` and the analytic factor `u` coming from the fiber-only product.
-/

open Filter

theorem exists_ball_eq_divisorCanonicalProduct_div_pow_eq
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ ε > 0, ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧
      u z₀ ≠ 0 ∧
        ∀ z : ℂ, z ∈ Metric.ball z₀ ε → z ≠ z₀ →
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
            (divisorComplementCanonicalProduct m f z₀ z) * u z := by
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  have hfib : ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧
          (fun z : ℂ => divisorPartialProduct m f fiber z) =ᶠ[𝓝 z₀]
            fun z : ℂ => (z - z₀) ^ fiber.card • u z := by
    simpa [fiber, divisorPartialProduct] using
      (exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber (m := m) (f := f) (z₀ := z₀)
        (s := fiber) (by rfl : fiber ⊆ fiber))
  rcases hfib with ⟨u, huA, hu0, huEq⟩
  have hmem : {z : ℂ | divisorPartialProduct m f fiber z =
      (z - z₀) ^ fiber.card • u z} ∈ 𝓝 z₀ := huEq
  rcases Metric.mem_nhds_iff.1 hmem with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, u, huA, hu0, ?_⟩
  have hq :
      TendstoLocallyUniformlyOn (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
        ((Set.univ : Set ℂ) \ {z₀}) :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) (k := fiber.card)
  have hcomp :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
    (z₀ := z₀) h_sum
  intro z hz hzne
  have hz' : z ∈ ((Set.univ : Set ℂ) \ {z₀}) := by
    refine ⟨by simp, ?_⟩
    simpa [Set.mem_singleton_iff] using hzne
  have hF : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card) (Filter.atTop : Filter _)
        (𝓝 ((divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)) :=
    hq.tendsto_at hz'
  have hG0 : Tendsto  (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s z) (Filter.atTop : Filter _)
        (𝓝 (divisorComplementCanonicalProduct m f z₀ z)) :=
    hcomp.tendsto_at (by simp : z ∈ (Set.univ : Set ℂ))
  have hG : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorComplementPartialProduct m f z₀ s z) * u z) (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) :=
    (hG0.mul tendsto_const_nhds)
  have hsub : ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      fiber ⊆ s := eventually_atTop_subset_fiberFinset (f := f) z₀
  have heq_eventually :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
        (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card
          = (divisorComplementPartialProduct m f z₀ s z) * u z := by
    filter_upwards [hsub] with s hs
    have hsplit :
        divisorPartialProduct m f s z =
          divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simpa [fiber] using
        (divisorPartialProduct_eq_fiber_mul_complement_of_subset (m := m) (f := f) (z₀ := z₀)
          (z := z) (s := s) hs)
    have hfibz :
        divisorPartialProduct m f fiber z = (z - z₀) ^ fiber.card • u z := by
      exact hball hz
    have hzpow : (z - z₀) ^ fiber.card ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hzne)
    set a : ℂ := (z - z₀) ^ fiber.card
    have ha : a ≠ 0 := by simpa [a] using hzpow
    set c : ℂ := divisorComplementPartialProduct m f z₀ s z with hc
    rw [hsplit, hfibz, smul_eq_mul]
    calc
      ((a * u z) * c) / a
          = (a * (u z * c)) / a := by simp [mul_assoc]
      _ = u z * c := by
            simpa [mul_assoc] using (mul_div_cancel_left₀ (u z * c) ha)
      _ = c * u z := by ac_rfl
      _ = (divisorComplementPartialProduct m f z₀ s z) * u z := by
            simp [c]
  have hG' :
      Tendsto
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) := by
    have heq' :
        ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
          (divisorComplementPartialProduct m f z₀ s z) * u z
            = (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card := by
      filter_upwards [heq_eventually] with s hs
      exact hs.symm
    exact (hG.congr' heq')
  exact tendsto_nhds_unique hF hG'

/-!
## Boundedness of the quotient on a punctured ball

We only need boundedness of the analytic factor `u` near `z₀`, so `ContinuousAt` at `z₀` suffices.
-/

theorem bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, BddAbove (norm ∘ (fun z : ℂ =>
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
      ((Metric.ball z₀ r) \ {z₀})) := by
  rcases exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
    (z₀ := z₀) with ⟨ε, hε, u, huA, hu0, hEq⟩
  have huC : ContinuousAt u z₀ := huA.continuousAt
  have hpre : {z : ℂ | ‖u z - u z₀‖ < 1} ∈ 𝓝 z₀ := by
    have : u ⁻¹' Metric.ball (u z₀) (1 : ℝ) ∈ 𝓝 z₀ :=
      huC.preimage_mem_nhds (Metric.ball_mem_nhds (u z₀) (by norm_num))
    simpa [Metric.ball, dist_eq_norm, Set.preimage] using this
  rcases Metric.mem_nhds_iff.1 hpre with ⟨r0, hr0pos, hr0sub⟩
  set r : ℝ := min (ε / 2) r0
  have hrpos : 0 < r := lt_min (by nlinarith [hε]) hr0pos
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by nlinarith [hε])
  have huBound : ∀ z ∈ Metric.ball z₀ r, ‖u z‖ ≤ ‖u z₀‖ + 1 := by
    intro z hz
    have hz0 : z ∈ Metric.ball z₀ r0 := by
      have : r ≤ r0 := min_le_right _ _
      exact Metric.ball_subset_ball this hz
    have hdiff : ‖u z - u z₀‖ < 1 := hr0sub hz0
    have htri : ‖u z‖ ≤ ‖u z - u z₀‖ + ‖u z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        (norm_add_le (u z - u z₀) (u z₀))
    have : ‖u z‖ ≤ 1 + ‖u z₀‖ := le_trans htri (by nlinarith [le_of_lt hdiff])
    nlinarith [this]
  have hdiffC :
      DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcontC : ContinuousOn (divisorComplementCanonicalProduct m f z₀) (Metric.closedBall z₀ r) :=
    (hdiffC.continuousOn).mono (by intro z hz; simp)
  have hK : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall _ _
  rcases (isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn hcontC).isBounded) with ⟨C, hC⟩
  refine ⟨r, hrpos, ⟨C * (‖u z₀‖ + 1), ?_⟩⟩
  rintro _ ⟨z, hzset, rfl⟩
  rcases hzset with ⟨hzr, hzne⟩
  have hz_in_ε : z ∈ Metric.ball z₀ ε := Metric.ball_subset_ball hr_lt_ε.le hzr
  have hz_ne : z ≠ z₀ := by simpa [Set.mem_singleton_iff] using hzne
  have hq :
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
        = divisorComplementCanonicalProduct m f z₀ z * u z :=
    hEq z hz_in_ε hz_ne
  have hCz : ‖divisorComplementCanonicalProduct m f z₀ z‖ ≤ C := by
    have hzK : z ∈ Metric.closedBall z₀ r := Metric.mem_closedBall.2 (le_of_lt hzr)
    exact hC _ ⟨z, hzK, rfl⟩
  have huZ : ‖u z‖ ≤ ‖u z₀‖ + 1 := huBound z hzr
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) hCz
  have hmul : ‖divisorComplementCanonicalProduct m f z₀ z * u z‖ ≤ C * (‖u z₀‖ + 1) := by
    calc
      ‖divisorComplementCanonicalProduct m f z₀ z * u z‖
          = ‖divisorComplementCanonicalProduct m f z₀ z‖ * ‖u z‖ := by simp
      _ ≤ C * (‖u z₀‖ + 1) := by
            exact mul_le_mul hCz huZ (norm_nonneg _) hCnonneg
  simpa [Function.comp, hq] using hmul

/-!
## Nonvanishing of the complement canonical product near `z₀`

Pointwise, the complement canonical product is an infinite product of factors of the form `1 + aₚ`
with `∑ ‖aₚ‖` summable, hence the product is nonzero.
-/

theorem divisorComplementCanonicalProduct_ne_zero_at
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z₀ / divisorZeroIndex₀_val p)
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ := fun p => Φ p - 1
  have hΦ_ne : ∀ p, Φ p ≠ 0 := by
    intro p
    by_cases hp : divisorZeroIndex₀_val p = z₀
    · simp [Φ, hp]
    · have hval : divisorZeroIndex₀_val p ≠ z₀ := hp
      have hz : z₀ / divisorZeroIndex₀_val p ≠ (1 : ℂ) := by
        intro h
        by_cases hp0 : divisorZeroIndex₀_val p = 0
        · have : z₀ / divisorZeroIndex₀_val p = (0 : ℂ) := by simp [hp0]
          have h01 := h
          rw [this] at h01
          exact (show False from (by simpa using (show (0 : ℂ) ≠ (1 : ℂ) from by simp) h01))
        · have : z₀ = divisorZeroIndex₀_val p := (div_eq_one_iff_eq hp0).1 h
          exact hval this.symm
      have hE : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
        intro h0
        have : z₀ / divisorZeroIndex₀_val p = (1 : ℂ) :=
          (weierstrassFactor_eq_zero_iff (m := m) (z := z₀ / divisorZeroIndex₀_val p)).1 h0
        exact hz this
      simp [Φ, hp, hE]
  have hz0_le : ‖z₀‖ ≤ max ‖z₀‖ 1 := le_max_left _ _
  set R : ℝ := max ‖z₀‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin : ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
        2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ‖a p‖ ≤ u p := by
    filter_upwards [h_big] with p hp
    have ha_pos : 0 < ‖divisorZeroIndex₀_val p‖ := lt_trans (by nlinarith [hRpos]) hp
    have hz_div : ‖z₀ / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
      have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
        simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
      have hmul_le : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (norm_nonneg _))
        exact hz0_le
      have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        mul_lt_mul_of_pos_left hinv hRpos
      have hlt : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        lt_of_le_of_lt hmul_le hmul_lt
      have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
        have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
        have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
        rw [this]
        field_simp [hRne]
      have hnorm : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      have hzlt : ‖z₀ / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
        calc
          ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
          _ < R * (2 * R)⁻¹ := hlt
          _ = (1 / 2 : ℝ) := hRhalf
      exact le_of_lt hzlt
    have hE :
        ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z₀ / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z₀‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z₀‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z₀) hz0_le (m + 1)
      gcongr
    have hp_ne : divisorZeroIndex₀_val p ≠ z₀ := by
      intro h
      have : ‖divisorZeroIndex₀_val p‖ ≤ R := by
        simp [h, R]  -- `‖z₀‖ ≤ max ‖z₀‖ 1`
      exact (not_lt_of_ge this) (lt_trans (by nlinarith [hRpos]) hp)
    have ha : ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := by
      simp [a, Φ, hp_ne, sub_eq_add_neg]
    calc
      ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := ha
      _ ≤ 4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) := by
            simpa [sub_eq_add_neg, add_comm] using hE
      _ ≤ 4 * (R ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) := by
            gcongr
      _ = u p := by
            simp [u, mul_assoc, mul_comm]
  have hsum_norm : Summable (fun p => ‖a p‖) := by
    refine (Summable.of_norm_bounded_eventually (E := ℝ) (f := fun p => ‖a p‖) (g := u) hu ?_)
    filter_upwards [hBound] with p hp
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (a p))] using hp
  have htprod_ne :
      (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (R := ℂ) (f := a) (hf := fun p => by
      simpa [a, Φ, add_sub_cancel] using hΦ_ne p) hsum_norm
  have : (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) =
      divisorComplementCanonicalProduct m f z₀ z₀ := by
    simp [a, Φ, divisorComplementCanonicalProduct, divisorComplementFactor_def]
  exact by
    intro h0
    exact htprod_ne (by simpa [this] using h0)


/-!
## Eventually: partial products factor at `z₀` with the fiber multiplicity

Along `atTop`, sufficiently large partial products contain the fiber, hence each such partial
product is locally divisible by `(z - z₀)^k`, where `k` is the fiber cardinality.
-/


/-!
## On `𝓝[≠] z₀`, large partial product quotients agree with an analytic function

This is the punctured-neighborhood version of
`eventually_exists_analyticAt_eq_pow_smul_divisorPartialProduct`,
obtained by dividing the factorization by `(z - z₀)^k` away from `z₀`.
-/



end Complex.Hadamard

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Removable singularities and multiplicities for divisor-indexed canonical products

Building on quotient convergence and boundedness on punctured balls, this file proves removable
singularity results and identifies the exact zero multiplicity of `divisorCanonicalProduct`.
-/

@[expose] section

open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set

namespace Complex.Hadamard

/-!
## Differentiability of the quotient on `ℂ \ {z₀}`

The quotient of the infinite product by `(z - z₀)^k` is holomorphic on the punctured plane.
-/

theorem differentiableOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (k : ℕ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    DifferentiableOn ℂ (fun z : ℂ => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hdiff_prod : DifferentiableOn ℂ (divisorPartialProduct m f s) (Set.univ : Set ℂ) := by
    exact (differentiable_divisorPartialProduct m f s).differentiableOn
  have hdiff_den : DifferentiableOn ℂ (fun z : ℂ => (z - z₀) ^ k) ((Set.univ : Set ℂ) \ {z₀}) := by
    have : Differentiable ℂ (fun z : ℂ => (z - z₀) ^ k) := by
      fun_prop
    exact this.differentiableOn
  by_cases hk : k = 0
  · subst hk
    simpa [pow_zero] using! (hdiff_prod.mono (by intro z hz; exact hz.1))
  · have hne : ∀ z ∈ ((Set.univ : Set ℂ) \ {z₀}), (fun z : ℂ => (z - z₀) ^ k) z ≠ 0 := by
      intro z hz
      have hz' : z ≠ z₀ := by
        simpa [Set.mem_sdiff, Set.mem_singleton_iff] using hz.2
      exact pow_ne_zero _ (sub_ne_zero.mpr hz')
    have hdiff_inv :
        DifferentiableOn ℂ (fun z : ℂ => ((z - z₀) ^ k)⁻¹) ((Set.univ : Set ℂ) \ {z₀}) :=
      hdiff_den.inv hne
    simpa [div_eq_mul_inv] using! (hdiff_prod.mono (by intro z hz; exact hz.1)).mul hdiff_inv

theorem differentiableOn_divisorCanonicalProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) : DifferentiableOn ℂ
      (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z; simp
    simp [hset]
  have hconv :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) h_sum (z₀ := z₀) (k := k)
  refine hconv.differentiableOn ?_ hopen
  refine Filter.Eventually.of_forall ?_
  intro s
  exact differentiableOn_divisorPartialProduct_div_pow_sub (m := m) (f := f) (z₀ := z₀) (k := k) s

/-!
## Removable singularity for the quotient at `z₀`

Using punctured-ball boundedness and punctured differentiability, we obtain a holomorphic extension
of the quotient at `z₀` via `Mathlib.Analysis.Complex.RemovableSingularity`.
-/

theorem differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, DifferentiableOn ℂ (Function.update
          (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
            (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
          (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
                (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
        (Metric.ball z₀ r) := by
  rcases bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall (m := m) (f := f)
      (h_sum := h_sum) (z₀ := z₀) with ⟨r, hrpos, hbdd⟩
  refine ⟨r, hrpos, ?_⟩
  have hnhds : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hrpos
  have hdiff : DifferentiableOn ℂ (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      ((Metric.ball z₀ r) \ {z₀}) := by
    have hglob :=
      differentiableOn_divisorCanonicalProduct_div_pow_sub
        (m := m) (f := f) h_sum (z₀ := z₀)
        (k := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
    refine hglob.mono ?_
    intro z hz
    exact ⟨by simp, hz.2⟩
  have hb : BddAbove (norm ∘ (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
      (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
    ((Metric.ball z₀ r) \ {z₀})) := hbdd
  simpa using
    (Complex.differentiableOn_update_limUnder_of_bddAbove (f := fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      (s := Metric.ball z₀ r) (c := z₀) hnhds hdiff hb)

theorem analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : AnalyticAt ℂ (Function.update (fun z : ℂ =>
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
        (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
      z₀ := by
  rcases
      differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) h_sum (z₀ := z₀) with ⟨r, hrpos, hdiff⟩
  let g : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  have hcont : ContinuousAt g z₀ :=
    (hdiff.differentiableAt (Metric.ball_mem_nhds z₀ hrpos)).continuousAt
  have hd :
      ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ g z := by
    have hballWithin : Metric.ball z₀ r ∈ 𝓝[≠] z₀ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_
      refine ⟨Metric.ball z₀ r, Metric.ball_mem_nhds z₀ hrpos, ?_⟩
      intro z hz
      exact hz.1
    filter_upwards [hballWithin] with z hz
    exact (hdiff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  simpa [g] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hcont

/-- A removable analytic quotient for
`divisorCanonicalProduct m f univ z / (z - z₀)^k`, where `k` is the divisor fiber cardinality at
`z₀`. -/
theorem exists_analyticAt_divisorCanonicalProduct_quotient
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ q : ℂ → ℂ,
      AnalyticAt ℂ q z₀ ∧
        q z₀ =
          limUnder (𝓝[≠] z₀) (fun z : ℂ =>
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ∧
        ∀ z : ℂ, z ≠ z₀ →
          q z =
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  let q : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using
      analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀)
  · simp [q]
  · intro z hz
    simp [q, Function.update_of_ne hz]

/-!
## Exact multiplicity of the divisor canonical product

At each `z₀`, the zero multiplicity of `divisorCanonicalProduct` equals the fiber cardinality
`card (divisorZeroIndex₀_fiberFinset z₀)`.
-/

theorem analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  set k : ℕ := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  let q0 : ℂ → ℂ := fun z => F z / (z - z₀) ^ k
  rcases exists_analyticAt_divisorCanonicalProduct_quotient
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) with
    ⟨q, hqA, hq_self, hq_ne⟩
  have hdiff_univ : DifferentiableOn ℂ F (Set.univ : Set ℂ) :=
    differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have han : AnalyticAt ℂ F z₀ := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro z
    have : DifferentiableWithinAt ℂ F (Set.univ : Set ℂ) z := hdiff_univ z (by simp)
    exact this.differentiableAt (by simp)
  rcases
      exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
    with ⟨ε, hε, u, huA, hu0, hEq⟩
  let g : ℂ → ℂ := fun z => (divisorComplementCanonicalProduct m f z₀ z) * u z
  have hcompDiff : DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcompCont : ContinuousAt (divisorComplementCanonicalProduct m f z₀) z₀ :=
    (hcompDiff z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hgCont : ContinuousAt g z₀ := (hcompCont.mul huA.continuousAt)
  have hg0 : g z₀ ≠ 0 := by
    have hcomp0 : divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 :=
      divisorComplementCanonicalProduct_ne_zero_at (m := m) (f := f) (z₀ := z₀) h_sum
    exact mul_ne_zero hcomp0 hu0
  have hne_mem : ∀ᶠ z in 𝓝[≠] z₀, z ∈ (({z₀} : Set ℂ)ᶜ) :=
    Filter.eventually_of_mem
      (self_mem_nhdsWithin : (({z₀} : Set ℂ)ᶜ) ∈ 𝓝[≠] z₀) (fun _ hz => hz)
  have hne : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := by
    filter_upwards [hne_mem] with z hz
    simpa [Set.mem_compl_singleton_iff] using hz
  have ht_q0 : Tendsto q0 (𝓝[≠] z₀) (𝓝 (g z₀)) := by
    have hball : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε :=
      Filter.eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hε)) (fun _ hz => hz)
    have heq : q0 =ᶠ[𝓝[≠] z₀] g := by
      filter_upwards [hball, hne] with z hz hzne
      have hq := hEq z hz hzne
      simpa [q0, F, k, g, smul_eq_mul] using hq
    exact (hgCont.continuousWithinAt.tendsto.congr' heq.symm)
  have hlim : limUnder (𝓝[≠] z₀) q0 = g z₀ := ht_q0.limUnder_eq
  have hq0 : q z₀ ≠ 0 := by
    have hq_self' : q z₀ = limUnder (𝓝[≠] z₀) q0 := by
      simpa [q0, F, k] using hq_self
    have : q z₀ = g z₀ := hq_self'.trans hlim
    exact this.symm ▸ hg0
  have heq_punct : (fun z : ℂ => F z) =ᶠ[𝓝[≠] z₀] fun z : ℂ => (z - z₀) ^ k • q z := by
    filter_upwards [hne] with z hz
    have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz
    have hmul : (z - z₀) ^ k * q0 z = F z := by
      calc
        (z - z₀) ^ k * q0 z
            = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                simp [q0, div_eq_mul_inv, mul_assoc]
        _ = F z := by
              simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
    have : F z = (z - z₀) ^ k * q z := by
      calc
        F z = (z - z₀) ^ k * q0 z := hmul.symm
        _ = (z - z₀) ^ k * q z := by simp [hq]
    simpa [smul_eq_mul] using this
  have hcontF : ContinuousAt F z₀ :=
    (hdiff_univ z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hcontq : ContinuousAt q z₀ := hqA.continuousAt
  have h_at_z0 : F z₀ = (z₀ - z₀) ^ k • q z₀ := by
    have ht1 : Tendsto F (𝓝[≠] z₀) (𝓝 (F z₀)) := hcontF.continuousWithinAt.tendsto
    have hpow :
        Tendsto (fun z : ℂ => (z - z₀) ^ k) (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k)) :=
      ((continuousAt_id.sub continuousAt_const).pow k).continuousWithinAt.tendsto
    have ht2 :
        Tendsto (fun z : ℂ => (z - z₀) ^ k • q z) (𝓝[≠] z₀)
          (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      hpow.mul (hcontq.continuousWithinAt.tendsto)
    have ht2' : Tendsto F (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      ht2.congr' heq_punct.symm
    exact tendsto_nhds_unique ht1 ht2'
  have hfac : ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ k • q z := by
    have hball1 : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by norm_num)
    have hball1' : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ 1 :=
      Filter.eventually_of_mem hball1 (fun _ hz => hz)
    filter_upwards [hball1'] with z _hz
    by_cases hz0 : z = z₀
    · subst hz0
      simpa using h_at_z0
    · have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz0)
      have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz0
      have hmul : (z - z₀) ^ k * q0 z = F z := by
        calc
          (z - z₀) ^ k * q0 z
              = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                  simp [q0, div_eq_mul_inv, mul_assoc]
          _ = F z := by
                simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
      have : F z = (z - z₀) ^ k * q z := by
        calc
          F z = (z - z₀) ^ k * q0 z := hmul.symm
          _ = (z - z₀) ^ k * q z := by simp [hq]
      simpa [smul_eq_mul] using this
  have hk' : analyticOrderAt F z₀ = k :=
    (han.analyticOrderAt_eq_natCast (n := k)).2 ⟨q, hqA, hq0, hfac⟩
  have hkNat : analyticOrderNatAt F z₀ = k := by
    simp [analyticOrderNatAt, hk']
  simpa [F, k] using hkNat

/-!
## Canonical product has the same analytic order as `f` away from the origin

Away from `0`, the analytic order of the divisor-indexed canonical product agrees with that of `f`
(for differentiable `f`), assuming the standard summability hypothesis.
-/

theorem analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      analyticOrderNatAt f z₀ := by
  have hcp :
      analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
        (divisorZeroIndex₀_fiberFinset (f := f) z₀).card :=
    analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
  have hfib :
      (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ :=
    divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt (hf := hf) (z₀ := z₀) hz₀
  simpa [hfib] using hcp

end Complex.Hadamard

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/


/-!
# Hadamard factorization (preliminaries)

This file develops preliminary lemmas towards Hadamard factorization for entire functions on `ℂ`.
Zeros are indexed with multiplicity using `MeromorphicOn.divisor`, then assembled into the
corresponding canonical product.

## Main definitions

- `Complex.Hadamard.divisorZeroIndex`, `Complex.Hadamard.divisorZeroIndex₀`: index types enumerating
  zeros with multiplicity.
- `Complex.Hadamard.divisorCanonicalProduct`: the canonical product indexed by `divisorZeroIndex₀`.
- `Complex.Hadamard.divisorComplementCanonicalProduct`: the canonical product with the fiber over a
  fixed point `z₀` removed.

## Main results

- The support of the divisor is discrete and countable, and meets compact sets in finitely many
  points.
- Under the standard summability hypothesis, the canonical product converges uniformly on compact
  sets, and its analytic order agrees with the expected multiplicity away from `0`.
-/

@[expose] section

namespace Complex.Hadamard

/-!
## Nonvanishing helpers for Weierstrass factors
-/

open scoped Topology
open Set

/-!
## Local finiteness on compact sets

For `D : Function.locallyFinsuppWithin U ℤ`, the support is *locally finite within `U`*.
Hence any compact `K ⊆ U` meets `D.support` only finitely often.

This yields “eventually in `cofinite`” bounds for divisor-indexed products.
-/

/-!
## Entire functions are never locally zero (under a global nontriviality witness)

If `f` is differentiable on `ℂ` and not identically zero, then it is not locally zero anywhere,
hence `analyticOrderAt f z ≠ ⊤` for all `z`.
-/

lemma analyticOrderAt_ne_top_of_exists_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
  rcases hnot with ⟨z1, hz1⟩
  have hf_an : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := by
    intro z hz
    exact (Differentiable.analyticAt (f := f) hf z)
  have hz1_not_top : analyticOrderAt f z1 ≠ ⊤ := by
    have : analyticOrderAt f z1 = 0 :=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 hz1
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf := hf_an)
    (U := (Set.univ : Set ℂ)) (x := z1) (y := z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) hz1_not_top

/-!
## Avoiding zeros on a circle

If `f` is entire and not identically zero, and if a radius `r > 0` is different from the norms of
all (nonzero) divisor-indexed zeros inside an ambient bound `B`, then `f` has no zeros on the circle
`‖z‖ = r`.
-/

lemma no_zero_on_sphere_of_forall_val_norm_ne
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    {B r : ℝ} (hrpos : 0 < r) (hBr : r ≤ B) (hr_not : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      ‖divisorZeroIndex₀_val p‖ ≤ B → r ≠ ‖divisorZeroIndex₀_val p‖) :
    ∀ u : ℂ, ‖u‖ = r → f u ≠ 0 := by
  intro u hur
  have hu0 : u ≠ 0 := by
    intro hu0
    subst hu0
    have : (0 : ℝ) = r := by simpa using hur
    exact (ne_of_gt hrpos) this.symm
  intro hfu0
  have hnotTop : analyticOrderAt f u ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (f := f) hf hnot u
  have hord_ne0 : analyticOrderNatAt f u ≠ 0 := by
    intro h0
    have hEN : (analyticOrderNatAt f u : ENat) = 0 := by simp [h0]
    have hAt0 : analyticOrderAt f u = 0 := by
      have hcast : (analyticOrderNatAt f u : ENat) = analyticOrderAt f u :=
        Nat.cast_analyticOrderNatAt (f := f) (z₀ := u) hnotTop
      simpa [hcast] using hEN
    have han : AnalyticAt ℂ f u := Differentiable.analyticAt (f := f) hf u
    exact ((han.analyticOrderAt_eq_zero).1 hAt0) hfu0
  have hcard_pos : 0 < (divisorZeroIndex₀_fiberFinset (f := f) u).card := by
    have hcard :=
      divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt (hf := hf) (z₀ := u) hu0
    have : 0 < analyticOrderNatAt f u := Nat.pos_of_ne_zero hord_ne0
    simpa [hcard] using this
  rcases Finset.card_pos.mp hcard_pos with ⟨p, hp⟩
  have hpval : divisorZeroIndex₀_val p = u :=
    (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := u) p).1 hp
  have hpB : ‖divisorZeroIndex₀_val p‖ ≤ B := by
    have : ‖divisorZeroIndex₀_val p‖ = r := by simp [hpval, hur]
    simpa [this] using hBr
  have : r ≠ ‖divisorZeroIndex₀_val p‖ := hr_not p hpB
  exact this (by simp [hpval, hur])

/-!
## The divisor canonical product vanishes at indexed zeros

If one of the factors is `0` at `z`, then the infinite product is `0`.
-/



/-!
## The fiber finite product has the expected order at `z₀`

This packages the finite multiplicity calculation for the specific finset corresponding to the fiber
`{p | divisorZeroIndex₀_val p = z₀}`.
-/



/-!
## Exact multiplicity of the divisor canonical product

The infinite canonical product has precisely the zero multiplicities encoded by the divisor index.
The proof is supplied by the quotient/removable-singularity layer, and the
statements here record the multiplicity theorem at the level where the product is introduced.
-/

/-- The analytic order of the divisor-indexed canonical product at `z₀` is the number of
divisor indices lying over `z₀`. -/
theorem analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hNat :
      analyticOrderNatAt F z₀ = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    simpa [F] using
      (analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀))
  have hdiffOn : DifferentiableOn ℂ F (Set.univ : Set ℂ) := by
    simpa [F] using differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hdiff : Differentiable ℂ F := by
    intro z
    exact (hdiffOn z (by simp)).differentiableAt (by simp)
  have hnotTop : analyticOrderAt F z₀ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hdiff)
      ⟨0, by simp [F, divisorCanonicalProduct_zero]⟩ z₀
  have hcast : (analyticOrderNatAt F z₀ : ℕ∞) = analyticOrderAt F z₀ :=
    Nat.cast_analyticOrderNatAt (f := F) (z₀ := z₀) hnotTop
  have hNatCast :
      (analyticOrderNatAt F z₀ : ℕ∞) =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simp [hNat]
  simpa [F, hcast] using hNatCast

/-- Away from the indexed divisor, the divisor canonical product is nonzero. -/
theorem divisorCanonicalProduct_ne_zero_of_forall_ne
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    {z : ℂ} (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) z ≠ 0 := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hfiber_empty : divisorZeroIndex₀_fiberFinset (f := f) z = ∅ := by
    ext p
    constructor
    · intro hp
      exact False.elim (hz p ((mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z) p).1 hp).symm)
    · intro hp
      simp at hp
  have horder :
      analyticOrderAt F z = (0 : ℕ∞) := by
    have h :=
      analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z)
    simpa [F, hfiber_empty] using h
  have han : AnalyticAt ℂ F z := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro w
    exact (((differentiableOn_divisorCanonicalProduct_univ m f h_sum) w
      (by simp)).differentiableAt (by simp))
  exact (han.analyticOrderAt_eq_zero).1 horder

/-- The logarithmic derivative of a genus-one divisor canonical product away from its indexed
divisor, with product nonvanishing derived from the exact zero-multiplicity theorem. -/
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
  logDeriv_divisorCanonicalProduct_one_eq_tsum h_sum hz
    (divisorCanonicalProduct_ne_zero_of_forall_ne 1 f h_sum hz)


/-!
## Refining the factorization: factoring out `(z - z₀)^k` using the fiber-only product

When `s` contains the fiber finset, we can write the partial product as

`divisorPartialProduct s = (z - z₀)^k • (divisorComplementPartialProduct s * u)`

where `u` is the analytic quotient coming from the fiber-only product.
-/




end Hadamard
end Complex

end

section
/-
Copyright (c) 2024 James Sundstrom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Sundstrom
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Annulus

In this file we define annuli in (pseudo)(e)metric spaces.

For a point `x` and radii `r R`, the set `Metric.annulusIoo x r R` consists of all `y` such that
`dist y x ∈ Set.Ioo r R`. We provide analogous definitions for `Ioc`, `Ico`, `Icc`, and also for the
half-infinite intervals `Ioi`, `Ici` (these are complements of `closedBall`/`ball`).

We also define `Metric.eannulusIxx` using `edist` (hence radii in `ℝ≥0∞`), and relate these to
`Metric.annulusIxx` via `ENNReal.ofReal` when `edist = ENNReal.ofReal ∘ dist`.

## Tags

annulus
-/

@[expose] section

open Set

open scoped ENNReal

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Annulus defined using `dist` -/







variable {x : X} {r R : ℝ}

































/-! ### Pairwise disjoint annuli over succ orders -/

open scoped Function -- required for scoped `on` notation

variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]




end Metric

namespace Metric

variable {X : Type*} [PseudoEMetricSpace X]

/-! ### Annulus defined using `edist` -/





















/-! ### Pairwise disjoint eannuli over succ orders -/

open scoped Function -- required for scoped `on` notation

variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]




end Metric

namespace Metric

/-! ### `ENNReal.ofReal` bridge lemmas in a pseudo metric space -/

variable {X : Type*} [PseudoMetricSpace X]
variable {x : X} {r R : ℝ}







end Metric

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# The Hadamard quotient

If `f` is entire, nontrivial, and the divisor-indexed canonical product of genus `m` converges,
then there is an entire zero-free function `H` with

`f z = H z * z ^ (ord₀ f) * divisorCanonicalProduct m f univ z`.

The quotient `H` is obtained as the meromorphic normal form of
`f / (z ^ (ord₀ f) * divisorCanonicalProduct ...)`.

The quotient construction here is centered at `0`.  General-center API is derived downstream by
translating the function; see `hadamard_factorization_of_order_centered`.

## Main results

* `exists_entire_nonzero_hadamardQuotient` : existence of `H`
* `hadamardDenom`, `differentiable_hadamardDenom`

Downstream: `HadamardFactorization/Summability` (Jensen counting), `Growth`, and `Order`
assemble the full factorization `hadamard_factorization_of_order`.

## References

* [tao246bComplexAnalysis], Theorem 22 for the finite-order Hadamard factorization strategy
* [boas1954] and [levin1980] for Weierstrass factors, canonical products, and the classical
  Hadamard product theorem
-/

@[expose] section

namespace Complex.Hadamard

open Filter Topology Set Complex

open scoped BigOperators Topology

/-- The denominator in the Hadamard quotient construction. -/
noncomputable def hadamardDenom (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ (analyticOrderNatAt f 0) * divisorCanonicalProduct m f (Set.univ : Set ℂ) z





theorem differentiable_divisorCanonicalProduct_univ (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
  intro z
  have hdiffOn :
      DifferentiableOn ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) :=
    differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  exact (hdiffOn z (by simp)).differentiableAt (by simp)

theorem analyticAt_divisorCanonicalProduct_univ (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
  (differentiable_divisorCanonicalProduct_univ m f h_sum).analyticAt z

theorem differentiable_hadamardDenom (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (hadamardDenom m f) := by
  have hcprod : Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
    exact differentiable_divisorCanonicalProduct_univ m f h_sum
  simpa [hadamardDenom] using! (differentiable_id.pow (analyticOrderNatAt f 0)).mul hcprod

theorem hadamardDenom_ne_zero_at {m : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) {z : ℂ} (hz : f z ≠ 0) : hadamardDenom m f z ≠ 0 := by
  have hf_not_top : ∀ w : ℂ, analyticOrderAt f w ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hf) hnot
  have han_f : AnalyticAt ℂ f z := hf.analyticAt z
  have horder_f : analyticOrderNatAt f z = 0 := by
    have : analyticOrderAt f z = 0 := (han_f.analyticOrderAt_eq_zero).2 hz
    have hcast : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z :=
      Nat.cast_analyticOrderNatAt (f := f) (z₀ := z) (hf_not_top z)
    have : (analyticOrderNatAt f z : ℕ∞) = 0 := by simp [hcast, this]
    exact_mod_cast this
  have han_cprod : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
    exact analyticAt_divisorCanonicalProduct_univ m f h_sum z
  by_cases hz0 : z = 0
  · subst hz0
    have hord0 : analyticOrderNatAt f 0 = 0 := by simpa using horder_f
    simp [hadamardDenom, hord0, divisorCanonicalProduct_zero]
  · have hp : z ^ (analyticOrderNatAt f 0) ≠ 0 := pow_ne_zero _ hz0
    have hcprod_order :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z = 0 := by
      simpa [horder_f] using
        (analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt (m := m) (hf := hf)
          (h_sum := h_sum) (z₀ := z) hz0)
    have hcprod_ne : divisorCanonicalProduct m f (Set.univ : Set ℂ) z ≠ 0 := by
      have hcprod_entire :
          Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
        exact differentiable_divisorCanonicalProduct_univ m f h_sum
      have hcprod_not_top :
          analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (hf := hcprod_entire)
          ⟨0, by simp [divisorCanonicalProduct_zero]⟩ z
      have hcprod_cast :
          (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z : ℕ∞) =
            analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
        Nat.cast_analyticOrderNatAt
          (f := divisorCanonicalProduct m f (Set.univ : Set ℂ)) (z₀ := z) hcprod_not_top
      have : analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z = 0 := by
        have :
            (analyticOrderNatAt
              (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z : ℕ∞) = 0 := by
          exact_mod_cast hcprod_order
        simp [hcprod_cast] at this
        simpa using this
      exact (han_cprod.analyticOrderAt_eq_zero).1 this
    exact mul_ne_zero hp hcprod_ne

lemma analyticOrderNatAt_divisorCanonicalProduct_zero
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 := by
  have hcprod_entire :
      Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
    exact differentiable_divisorCanonicalProduct_univ m f h_sum
  have hcprod_not_top :
      analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hcprod_entire)
      ⟨0, by simp [divisorCanonicalProduct_zero]⟩ 0
  have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 :=
    hcprod_entire.analyticAt 0
  have hcprod0 : divisorCanonicalProduct m f (Set.univ : Set ℂ) 0 ≠ 0 := by
    simp [divisorCanonicalProduct_zero]
  have : analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 :=
    (hcprodA.analyticOrderAt_eq_zero).2 hcprod0
  have hcast :
      (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 :=
    Nat.cast_analyticOrderNatAt
      (f := divisorCanonicalProduct m f (Set.univ : Set ℂ)) (z₀ := (0 : ℂ)) hcprod_not_top
  have :
      (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        0 := by
    simp [hcast, this]
  exact_mod_cast this

theorem analyticOrderNatAt_hadamardDenom_eq
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    analyticOrderNatAt (hadamardDenom m f) z = analyticOrderNatAt f z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hpowA : AnalyticAt ℂ (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have hpow_not_top :
        analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := (differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ 0
    have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 := by
      exact analyticAt_divisorCanonicalProduct_univ m f h_sum 0
    have hcprod0 :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 :=
      analyticOrderNatAt_divisorCanonicalProduct_zero (m := m) (f := f) h_sum
    have hid0 : analyticOrderNatAt (fun z : ℂ => z) 0 = 1 := by
      have hid_entire : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
      have hdiv :
          (MeromorphicOn.divisor (fun z : ℂ => z) (Set.univ : Set ℂ)) 0 =
            (analyticOrderNatAt (fun z : ℂ => z) 0 : ℤ) := by
        simpa using
          (divisor_univ_eq_analyticOrderNatAt_int
            (f := fun z : ℂ => z) hid_entire 0)
      have hdiv1 : (MeromorphicOn.divisor (fun z : ℂ => z) (Set.univ : Set ℂ)) 0 = 1 := by
        simpa using
          (MeromorphicOn.divisor_sub_const_self (z₀ := (0 : ℂ))
            (U := (Set.univ : Set ℂ)) (by simp))
      have : (analyticOrderNatAt (fun z : ℂ => z) 0 : ℤ) = 1 := by
        simpa [hdiv] using hdiv1
      exact_mod_cast this
    have hpow0 :
        analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 =
          analyticOrderNatAt f 0 := by
      have hidA : AnalyticAt ℂ (fun z : ℂ => z) 0 := by
        simpa [id] using! (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0)
      simpa [hid0] using! (analyticOrderNatAt_pow (hf := hidA) (n := analyticOrderNatAt f 0))
    have hmul :
        analyticOrderNatAt (hadamardDenom m f) 0 =
          analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 +
            analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 := by
      have hcprod_not_top' :
          analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero
          (hf := differentiable_divisorCanonicalProduct_univ m f h_sum)
          ⟨0, by simp [divisorCanonicalProduct_zero]⟩ 0
      simpa [hadamardDenom] using!
        analyticOrderNatAt_mul (hf := hpowA) (hg := hcprodA)
          (hf' := hpow_not_top) (hg' := hcprod_not_top')
    simp [hmul, hpow0, hcprod0]
  · have hpowA : AnalyticAt ℂ (fun z : ℂ => z ^ analyticOrderNatAt f 0) z := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have hpow_not_top :
        analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := (differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ z
    have hpow0 : analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z = 0 := by
      have hz' : (fun z : ℂ => z ^ analyticOrderNatAt f 0) z ≠ 0 := by
        simp [hz0]
      have : analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z = 0 :=
        ((hpowA).analyticOrderAt_eq_zero).2 hz'
      have hcast : (analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z : ℕ∞) =
          analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z :=
        Nat.cast_analyticOrderNatAt
          (f := fun z : ℂ => z ^ analyticOrderNatAt f 0) (z₀ := z) hpow_not_top
      have : (analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z : ℕ∞) = 0 := by
        simp [hcast, this]
      exact_mod_cast this
    have hcprod_eq :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z =
          analyticOrderNatAt f z :=
      analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt
        (m := m) (hf := hf) (h_sum := h_sum) (z₀ := z) hz0
    have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
      exact analyticAt_divisorCanonicalProduct_univ m f h_sum z
    have hcprod_not_top :
        analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := differentiable_divisorCanonicalProduct_univ m f h_sum)
        ⟨0, by simp [divisorCanonicalProduct_zero]⟩ z
    have hmul :
        analyticOrderNatAt (hadamardDenom m f) z =
          analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z +
            analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
      simpa [hadamardDenom] using!
        analyticOrderNatAt_mul (hf := hpowA) (hg := hcprodA)
          (hf' := hpow_not_top) (hg' := hcprod_not_top)
    simp [hmul, hpow0, hcprod_eq]

theorem divisor_hadamardDenom_eq
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) := by
  ext z
  have hden_entire : Differentiable ℂ (hadamardDenom m f) :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hf_entire : Differentiable ℂ f := hf
  have hden :
      (MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt (hadamardDenom m f) z : ℤ) := by
    simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := hadamardDenom m f) hden_entire z)
  have hfz :
      (MeromorphicOn.divisor f (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt f z : ℤ) := by
    simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := f) hf_entire z)
  simp [hden, hfz, analyticOrderNatAt_hadamardDenom_eq (m := m) (hf := hf) (h_sum := h_sum) z]

theorem divisor_hadamardQuotient_eq_zero
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) (Set.univ : Set ℂ) = 0 := by
  have hf_mero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hden_entire : Differentiable ℂ (hadamardDenom m f) :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hden_mero : MeromorphicOn (hadamardDenom m f) (Set.univ : Set ℂ) := by
    intro z hz
    exact (hden_entire.analyticAt z).meromorphicAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : hadamardDenom m f z1 ≠ 0 :=
    hadamardDenom_ne_zero_at (m := m) (f := f) hf ⟨z1, hz1⟩ h_sum hz1
  have hf_order_ne_top : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt f z ≠ ⊤ := by
    intro z hzU
    have hz1_ne_top : meromorphicOrderAt f z1 ≠ ⊤ := by
      have hfAt : MeromorphicAt f z1 := hf_mero z1 (by simp)
      have hcont : ContinuousAt f z1 := (hf.differentiableAt).continuousAt
      have hne_nhds : ∀ᶠ w in 𝓝 z1, f w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hz1
      have hne_nhdsNE : ∀ᶠ w in 𝓝[≠] z1, f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hfAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hf_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hden_order_ne_top :
      ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt (hadamardDenom m f) z ≠ ⊤ := by
    intro z hzU
    have hz1_ne_top : meromorphicOrderAt (hadamardDenom m f) z1 ≠ ⊤ := by
      have hdenAt : MeromorphicAt (hadamardDenom m f) z1 := hden_mero z1 (by simp)
      have hcont : ContinuousAt (hadamardDenom m f) z1 :=
        (hden_entire.differentiableAt).continuousAt
      have hne_nhds : ∀ᶠ w in 𝓝 z1, hadamardDenom m f w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hden1
      have hne_nhdsNE : ∀ᶠ w in 𝓝[≠] z1, hadamardDenom m f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hdenAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hden_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hinv_order_ne_top :
      ∀ z ∈ (Set.univ : Set ℂ),
        meromorphicOrderAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z ≠ ⊤ := by
    intro z hzU
    have hinv_mero :
        MeromorphicOn (fun z : ℂ => (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) :=
      hden_mero.inv
    have hz1_ne_top :
        meromorphicOrderAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 ≠ ⊤ := by
      have hinvAt : MeromorphicAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 :=
        hinv_mero z1 (by simp)
      have hcont_denom : ContinuousAt (hadamardDenom m f) z1 :=
        (hden_entire.differentiableAt).continuousAt
      have hcont : ContinuousAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 :=
        hcont_denom.inv₀ hden1
      have hinv1 : (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 ≠ 0 := by
        simpa using inv_ne_zero hden1
      have hne_nhds :
          ∀ᶠ w in 𝓝 z1, (fun z : ℂ => (hadamardDenom m f z)⁻¹) w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hinv1
      have hne_nhdsNE :
          ∀ᶠ w in 𝓝[≠] z1, (fun z : ℂ => (hadamardDenom m f z)⁻¹) w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hinvAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hinv_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hdiv_denom : MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) :=
    divisor_hadamardDenom_eq (m := m) (hf := hf) (h_sum := h_sum)
  calc
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) (Set.univ : Set ℂ)
        = MeromorphicOn.divisor
            (fun z : ℂ => f z * (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) := by
            simp [div_eq_mul_inv]
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) +
          MeromorphicOn.divisor (fun z : ℂ => (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) := by
          simpa using (MeromorphicOn.divisor_fun_mul (U := (Set.univ : Set ℂ))
            (f₁ := f) (f₂ := fun z => (hadamardDenom m f z)⁻¹) hf_mero (hden_mero.inv)
            hf_order_ne_top hinv_order_ne_top)
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) -
          MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) := by
          simp [sub_eq_add_neg]
    _ = 0 := by
          simp [hdiv_denom]

/-- The Hadamard quotient is an entire zero-free function when the canonical product has the
required convergence.  The hypothesis `hnot` excludes the identically zero function, for which the
discrete divisor/order bookkeeping used by Hadamard factorization is not the intended API. -/
theorem exists_entire_nonzero_hadamardQuotient
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z : ℂ, f z =
      H z * z ^ (analyticOrderNatAt f 0) * divisorCanonicalProduct m f (Set.univ : Set ℂ) z := by
  let denom : ℂ → ℂ := hadamardDenom m f
  let q : ℂ → ℂ := fun z => f z / denom z
  have hden_entire : Differentiable ℂ denom :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hq_mero : MeromorphicOn q (Set.univ : Set ℂ) := by
    intro z hzU
    have hf_m : MeromorphicAt f z := (hf.analyticAt z).meromorphicAt
    have hden_m : MeromorphicAt denom z := (hden_entire.analyticAt z).meromorphicAt
    simpa [q, denom, div_eq_mul_inv] using! (hf_m.mul hden_m.inv)
  let H : ℂ → ℂ := toMeromorphicNFOn q (Set.univ : Set ℂ)
  have hNF : MeromorphicNFOn H (Set.univ : Set ℂ) :=
    meromorphicNFOn_toMeromorphicNFOn q (Set.univ : Set ℂ)
  have hdivH : MeromorphicOn.divisor H (Set.univ : Set ℂ) = 0 := by
    have hdivq : MeromorphicOn.divisor q (Set.univ : Set ℂ) = 0 :=
      divisor_hadamardQuotient_eq_zero (m := m) (f := f) (hf := hf)
        (hnot := hnot) (h_sum := h_sum)
    simpa [H, hdivq] using
      (MeromorphicOn.divisor_of_toMeromorphicNFOn
        (f := q) (U := (Set.univ : Set ℂ)) hq_mero)
  have hA : AnalyticOnNhd ℂ H (Set.univ : Set ℂ) := by
    have :
        (0 : Function.locallyFinsuppWithin (Set.univ : Set ℂ) ℤ) ≤
          MeromorphicOn.divisor H (Set.univ : Set ℂ) := by
      simp [hdivH]
    exact (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd (h₁f := hNF)).1 (by simp [hdivH])
  have hH_entire : Differentiable ℂ H := by
    intro z
    exact (hA z (by simp)).differentiableAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : denom z1 ≠ 0 :=
    hadamardDenom_ne_zero_at (m := m) (f := f) hf ⟨z1, hz1⟩ h_sum hz1
  have hqA1 : AnalyticAt ℂ q z1 := by
    have hdenA1 : AnalyticAt ℂ denom z1 := hden_entire.analyticAt z1
    exact (hf.analyticAt z1).div hdenA1 hden1
  have hqNF1 : MeromorphicNFAt q z1 := hqA1.meromorphicNFAt
  have htoEq : toMeromorphicNFAt q z1 = q := (toMeromorphicNFAt_eq_self (f := q) (x := z1)).2 hqNF1
  have hH1 : H z1 = q z1 := by
    have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
    have : toMeromorphicNFOn q (Set.univ : Set ℂ) z1 = toMeromorphicNFAt q z1 z1 :=
      (toMeromorphicNFOn_eq_toMeromorphicNFAt (f := q) (U := (Set.univ : Set ℂ)) hq_mero hx)
    simpa [H, htoEq] using this
  have hH1_ne : H z1 ≠ 0 := by
    have : q z1 ≠ 0 := div_ne_zero hz1 hden1
    simpa [hH1] using this
  have hH_not_top : ∀ z : ℂ, analyticOrderAt H z ≠ ⊤ := by
    exact analyticOrderAt_ne_top_of_exists_ne_zero (hf := hH_entire) ⟨z1, hH1_ne⟩
  have hH_orderNat_zero : ∀ z : ℂ, analyticOrderNatAt H z = 0 := by
    intro z
    have hzdiv :
        (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = (analyticOrderNatAt H z : ℤ) := by
      simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := H) hH_entire z)
    have : (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = 0 := by
      simp [hdivH]
    have : (analyticOrderNatAt H z : ℤ) = 0 := by simpa [hzdiv] using this
    exact_mod_cast this
  have hH_ne : ∀ z : ℂ, H z ≠ 0 := by
    intro z
    have hcast : (analyticOrderNatAt H z : ℕ∞) = analyticOrderAt H z :=
      Nat.cast_analyticOrderNatAt (f := H) (z₀ := z) (hH_not_top z)
    have : analyticOrderAt H z = 0 := by
      have : (analyticOrderNatAt H z : ℕ∞) = 0 := by exact_mod_cast (hH_orderNat_zero z)
      simpa [hcast] using this
    exact ((hA z (by simp)).analyticOrderAt_eq_zero).1 this
  have hfA : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := fun z hzU => hf.analyticAt z
  have hdenA : AnalyticOnNhd ℂ denom (Set.univ : Set ℂ) := fun z hzU => hden_entire.analyticAt z
  have hprodA : AnalyticOnNhd ℂ (fun z => H z * denom z) (Set.univ : Set ℂ) :=
    (hA.mul hdenA)
  have hlocal : f =ᶠ[𝓝 z1] fun z => H z * denom z := by
    have hden_ne : ∀ᶠ z in 𝓝 z1, denom z ≠ 0 :=
      (hden_entire.differentiableAt.continuousAt.ne_iff_eventually_ne continuousAt_const).1 hden1
    have hH_eq_q : H =ᶠ[𝓝 z1] q := by
      have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
      have hloc :
          toMeromorphicNFOn q (Set.univ : Set ℂ) =ᶠ[𝓝 z1] toMeromorphicNFAt q z1 := by
        simpa [H] using (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (f := q)
          (U := (Set.univ : Set ℂ)) hq_mero hx)
      simpa [H, htoEq] using hloc
    filter_upwards [hden_ne, hH_eq_q] with z hzden hHz
    have hcancel : q z * denom z = f z := by
      dsimp [q]
      field_simp [hzden]
    calc
      f z = q z * denom z := hcancel.symm
      _ = H z * denom z := by simp [hHz]
  have hglob : f = fun z => H z * denom z :=
    AnalyticOnNhd.eq_of_eventuallyEq (hf := hfA) (hg := hprodA) hlocal
  refine ⟨H, hH_entire, hH_ne, ?_⟩
  intro z
  have hglobz : f z = H z * denom z := congrArg (fun g => g z) hglob
  simpa [denom, hadamardDenom, mul_assoc, mul_left_comm, mul_comm] using hglobz


/-!
## Boundedness on compact annuli (away from `z₀`)

On any compact set separated from `z₀`, the quotient by `(z - z₀)^k` is bounded.
-/


end Complex.Hadamard

end

section
/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Extra logarithmic counting API

This file collects basic logarithmic-counting identities used by the Hadamard factorization API.
-/

@[expose] section

open Filter Function MeromorphicOn Metric Real Set

namespace Function.locallyFinsuppWithin

variable {E : Type*} [NormedAddCommGroup E]

/-!
### Support of `toClosedBall`

On the closed ball of radius `|r|`, evaluation agrees with the original function; support points
lie in that ball and correspond bijectively with support points of the original function inside it.
-/

/-- A support point of `toClosedBall r D` lies in the closed ball of radius `|r|`. -/
lemma norm_le_abs_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : ‖z‖ ≤ |r| := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := (toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall, dist_zero_right] using hz_ball

/-- If `‖z‖ ≤ |r|`, then `toClosedBall r D` agrees with `D` at `z`. -/
lemma toClosedBall_eval_eq_of_norm_le_abs {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : ‖z‖ ≤ |r|) : toClosedBall r D z = D z := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := by
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f := D) hz_ball

/-- Support inside the ball is unchanged by restriction to the closed ball. -/
lemma mem_toClosedBall_support_of_mem_support_of_norm_le_abs
    {D : locallyFinsupp E ℤ} {r : ℝ} {z : E} (hzD : z ∈ D.support) (hzR : ‖z‖ ≤ |r|) :
    z ∈ (toClosedBall r D).support := by
  rw [Function.mem_support]
  rw [toClosedBall_eval_eq_of_norm_le_abs hzR]
  rwa [Function.mem_support] at hzD

/-- Support points of `toClosedBall r D` lie in the support of `D`. -/
lemma mem_support_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : z ∈ D.support := by
  have hnorm : ‖z‖ ≤ |r| := norm_le_abs_of_mem_toClosedBall_support hz
  rw [Function.mem_support] at hz ⊢
  rw [toClosedBall_eval_eq_of_norm_le_abs hnorm] at hz
  exact hz

/-- Total multiplicity of nonzero support points inside the closed ball of radius `|R|`. -/
noncomputable def massClosedBall₀ {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : locallyFinsupp E ℤ) (R : ℝ) : ℝ := by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset).filter
      (fun z => z ≠ (0 : E))).sum fun z => (D z : ℝ)


end Function.locallyFinsuppWithin

namespace Function.locallyFinsuppWithin

/-- Jensen's formula for the zero-divisor of an entire function on `ℂ`. -/
theorem logCounting_divisor_eq_circleAverage_sub_const_of_differentiable
    {R : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hR : R ≠ 0) :
    logCounting (divisor f ⊤) R =
      circleAverage (log ‖f ·‖) 0 R - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hmero : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f := f) hmero hR

end Function.locallyFinsuppWithin

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Positive-log estimates

Small estimates for `Real.log⁺` and for converting logarithmic growth bounds into exponential
bounds.
-/

@[expose] section

namespace Real

/-- For `0 ≤ x`, `log (1 + exp x) ≤ x + log 2`. -/
theorem log_one_add_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2 := by
  have hexp_one : (1 : ℝ) ≤ exp x := by
    simpa using (one_le_exp_iff.2 hx)
  have hadd : 1 + exp x ≤ 2 * exp x := by linarith
  have hlog : log (1 + exp x) ≤ log (2 * exp x) :=
    log_le_log (by positivity) hadd
  calc
    log (1 + exp x) ≤ log (2 * exp x) := hlog
    _ = log 2 + x := by simp [log_mul, add_comm]
    _ = x + log 2 := by ring

/-- If `y ≤ exp x` and `0 ≤ x`, then `log (1 + y) ≤ x + log 2`. -/
theorem log_one_add_le_add_log_two_of_le_exp {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : y ≤ exp x) :
    log (1 + y) ≤ x + log 2 := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hle : (1 : ℝ) + y ≤ 1 + exp x := by linarith
  exact (log_le_log hpos hle).trans (log_one_add_exp_le_add_log_two hx)

/-- A bound on `log (1 + y)` gives the corresponding exponential bound for `y`. -/
theorem le_exp_of_log_one_add_le {x y : ℝ} (hy : 0 ≤ y) (hxy : log (1 + y) ≤ x) :
    y ≤ exp x := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hone : 1 + y ≤ exp x := (log_le_iff_le_exp hpos).1 hxy
  linarith

/-- Lower bound for `log x` in terms of `log⁺ x⁻¹`. -/
theorem neg_posLog_inv_le_log (x : ℝ) : -log⁺ x⁻¹ ≤ log x := by
  linarith [posLog_sub_posLog_inv (x := x), posLog_nonneg (x := x)]

end Real

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Elementary exponential estimates

Small real exponential inequalities used to absorb polynomial and product factors into
finite-order growth bounds.
-/

@[expose] section

namespace Real




end Real

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Exponential bounds from logarithmic growth

Pointwise comparisons between `log (1 + ‖f x‖)`, `‖f x‖`, and `exp (C * r(x)^τ)` for
`r(x) ≥ 1`. Used in finite-order entire function theory and Hadamard factorization.

Also includes the real floor midpoint lemma used to match Weierstrass genus `⌊ρ⌋`.

## Main results

* `Real.log_norm_le_log_one_add_norm`, `Real.log_nonneg_mul_inv_norm_of_norm_le` : norm/log
  comparisons for growth bounds
* `Real.norm_le_exp_mul_rpow_of_log_growth`, `Real.log_growth_of_norm_le_exp_mul_rpow` :
  convert between log-growth and exp bounds
* `Real.sq_le_exp_const_mul_rpow` : absorb a quadratic factor into any positive exponential
  `rpow` margin
* `Real.exists_between_self_and_floor_add_one_same_floor` : genus-preserving midpoint exponent
* `Real.log_norm_le_of_log_one_add_growth_on_sphere` : sphere log-growth bound for Jensen's formula

## Tags

logarithm, exponential growth, finite order, Hadamard factorization
-/

@[expose] section

namespace Real

variable {α E : Type*} [SeminormedAddCommGroup E]

/-- For nonzero norm, `log ‖w‖ ≤ log (1 + ‖w‖)`. -/
theorem log_norm_le_log_one_add_norm (w : E) :
    Real.log ‖w‖ ≤ Real.log (1 + ‖w‖) := by
  by_cases h0 : ‖w‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
    exact Real.log_le_log hpos (by linarith [norm_nonneg w])

variable {F : Type*} [NormedAddCommGroup F]

/-- If `‖z‖ ≤ r`, then `log (r * ‖z‖⁻¹) ≥ 0`. -/
theorem log_nonneg_mul_inv_norm_of_norm_le {z : F} {r : ℝ} (hz : ‖z‖ ≤ r) :
    0 ≤ Real.log (r * ‖z‖⁻¹) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : (1 : ℝ) ≤ r * ‖z‖⁻¹ := by
      have : (1 : ℝ) ≤ r / ‖z‖ := (one_le_div hzpos).2 hz
      simpa [div_eq_mul_inv] using this
    exact Real.log_nonneg this

/-- If `z ≠ 0` and `‖z‖ ≤ R`, then `log 2 ≤ log (2R * ‖z‖⁻¹)`. -/
theorem log_two_le_log_two_mul_mul_inv_norm_of_norm_le {z : F} {R : ℝ} (hz0 : z ≠ 0)
    (hz : ‖z‖ ≤ R) :
    Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hRdiv : (1 : ℝ) ≤ R / ‖z‖ := (one_le_div hzpos).2 hz
  have hle2 : (2 : ℝ) ≤ (2 * R) * ‖z‖⁻¹ := by
    have : (2 : ℝ) ≤ 2 * (R / ‖z‖) := by nlinarith
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact Real.log_le_log (by norm_num) hle2

/-- An exponential bound with exponent `ρ` weakens to any larger exponent on bases at least `1`. -/
theorem norm_le_exp_mul_rpow_of_exponent_le
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (hρτ : ρ ≤ τ)
    (hbound : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ ρ)) : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ) := by
  intro x
  refine (hbound x).trans (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hr x) hρτ) hC

/-- A logarithmic growth bound gives a pointwise exponential norm bound after weakening the
exponent. -/
theorem norm_le_exp_mul_rpow_of_log_growth
    {f : α → E} {r : α → ℝ} {C ρ τ : ℝ} (hC : 0 ≤ C) (hr : ∀ x, 1 ≤ r x) (hρτ : ρ ≤ τ)
    (hlog : ∀ x, Real.log (1 + ‖f x‖) ≤ C * (r x) ^ ρ) : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ) := by
  intro x
  have hpow : (r x) ^ ρ ≤ (r x) ^ τ :=
    Real.rpow_le_rpow_of_exponent_le (hr x) hρτ
  have hlogτ : Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ :=
    (hlog x).trans (mul_le_mul_of_nonneg_left hpow hC)
  exact Real.le_exp_of_log_one_add_le (norm_nonneg (f x)) hlogτ

/-- Convert a pointwise exponential norm bound into a logarithmic growth bound. -/
theorem log_growth_of_norm_le_exp_mul_rpow
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (hbound : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C' > 0, ∀ x, Real.log (1 + ‖f x‖) ≤ C' * (r x) ^ τ := by
  refine ⟨C + Real.log 2, by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith, ?_⟩
  intro x
  have hX : (1 : ℝ) ≤ (r x) ^ τ := Real.one_le_rpow (hr x) hτ
  have hB : 0 ≤ C * (r x) ^ τ :=
    mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (hr x)) _)
  have hlog :
      Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ + Real.log 2 :=
    Real.log_one_add_le_add_log_two_of_le_exp (norm_nonneg _) hB (hbound x)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [hlog, hX, hlog2_nonneg]

/-- A pointwise exponential bound with real exponent can be weakened to a natural exponent. -/
theorem exists_norm_le_exp_mul_pow_of_rpow_bound
    {f : α → E} {r : α → ℝ} {τ : ℝ} {n : ℕ} (hr : ∀ x, 1 ≤ r x) (hτn : τ < (n : ℝ))
    (hbound : ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C > 0, ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ n) := by
  rcases hbound with ⟨C, hCpos, hC⟩
  have hweak :
      ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ (n : ℝ)) :=
    norm_le_exp_mul_rpow_of_exponent_le
      (f := f) (r := r) hCpos.le hr (le_of_lt hτn) hC
  refine ⟨C, hCpos, ?_⟩
  intro x
  have hpow : (r x) ^ (n : ℝ) = (r x) ^ n := Real.rpow_natCast (r x) n
  simpa [hpow] using hweak x


/-- If `r ≤ 2 * max x 1`, then `1 + r ≤ 3 * (1 + x)`. -/
theorem one_add_le_three_mul_one_add_of_le_two_mul_max {x r : ℝ} (hx : 0 ≤ x)
    (hr : r ≤ 2 * max x 1) :  1 + r ≤ 3 * (1 + x) := by
  have hmax : max x 1 ≤ 1 + x := max_le_iff.2 ⟨by linarith, by linarith⟩
  nlinarith

/-- A multiplicative radius comparison gives the corresponding exponential `rpow` comparison. -/
theorem exp_mul_rpow_le_exp_mul_rpow_of_le_mul
    {A B x y τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ : 0 ≤ τ) (hxy : x ≤ B * y) : Real.exp (A * x ^ τ) ≤ Real.exp ((A * B ^ τ) * y ^ τ) := by
  refine Real.exp_le_exp.2 ?_
  have hpow : x ^ τ ≤ (B * y) ^ τ := Real.rpow_le_rpow hx hxy hτ
  have hsplit : (B * y) ^ τ = B ^ τ * y ^ τ := by
    simpa using (Real.mul_rpow (x := B) (y := y) (z := τ) hB hy)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hpow.trans_eq hsplit) hA

/-- A midpoint between `ρ` and `⌊ρ⌋ + 1` has the same natural floor as `ρ`. -/
theorem exists_between_self_and_floor_add_one_same_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1 : ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set m : ℕ := Nat.floor ρ
  set τ : ℝ := (ρ + (m + 1 : ℝ)) / 2
  have hm : ρ < (m + 1 : ℝ) := by simpa [m] using Nat.lt_floor_add_one (a := ρ)
  have hτ : ρ < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < (m + 1 : ℝ) := by dsimp [τ]; linarith
  have hτ_nonneg : 0 ≤ τ := le_trans hρ (le_of_lt hτ)
  have hfloorτ : Nat.floor τ = m := by
    have hm_le_τ : (m : ℝ) ≤ τ := le_trans (Nat.floor_le hρ) (le_of_lt hτ)
    have hτ_lt_m1 : τ < (m : ℝ) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using hτ_lt
    exact (Nat.floor_eq_iff hτ_nonneg).2 ⟨hm_le_τ, hτ_lt_m1⟩
  exact ⟨τ, hτ, by simpa [m] using hτ_lt, hτ_nonneg, by simpa [m] using hfloorτ⟩

open Metric Complex

/-- On the sphere of radius `|R|`, a log `(1 + ‖f‖)` growth bound controls `log ‖f‖`. -/
theorem log_norm_le_of_log_one_add_growth_on_sphere {f : ℂ → ℂ} {C ρ R : ℝ}
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) |R|) : log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
  have hz_norm : ‖z‖ = |R| := by
    simpa [mem_sphere, dist_zero_right] using hz
  simpa [hz_norm] using le_trans (log_norm_le_log_one_add_norm (f z)) (hC z)

end Real

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Logarithmic counting from entire-function growth

Bounds on `logCounting` of the zero divisor from a logarithmic growth hypothesis on an entire
function. Used in Hadamard divisor summability and finite-order factorization.

## Main results

* `Function.locallyFinsuppWithin.logCounting_divisor_le_of_log_growth` : log-growth of order `ρ`
  controls log-counting on disks
* `Function.locallyFinsuppWithin.massClosedBall₀`, `log_two_mul_massClosedBall₀_le_logCounting` :
  compare zero mass in a ball with log-counting at twice the radius

## Tags

logarithmic counting, Jensen's formula, finite order, Hadamard factorization
-/

@[expose] section

open Filter Function MeromorphicOn Metric Real Set

namespace Function.locallyFinsuppWithin

/--
A logarithmic growth bound on an entire function controls its divisor log-counting on a disk.
-/
theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ} (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR0 : 0 < R) :
    logCounting (divisor f (Set.univ : Set ℂ)) R
      ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR : R ≠ 0 := ne_of_gt hR0
  have hEq :=
    logCounting_divisor_eq_circleAverage_sub_const_of_differentiable (f := f) hf hR
  have hf_sphere : MeromorphicOn f (sphere (0 : ℂ) |R|) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hInt : CircleIntegrable (fun z : ℂ => log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm hf_sphere
  have hbound_circle : ∀ z ∈ sphere (0 : ℂ) |R|,
      log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
    intro z hz
    exact log_norm_le_of_log_one_add_growth_on_sphere hC hz
  have hCircleAvg_le :
      circleAverage (fun z : ℂ => log ‖f z‖) 0 R ≤ C * (1 + |R|) ^ ρ :=
    circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
      (f := fun z => log ‖f z‖) hInt hbound_circle
  calc
    logCounting (divisor f (Set.univ : Set ℂ)) R
        = circleAverage (fun z : ℂ => log ‖f z‖) 0 R
            - log ‖meromorphicTrailingCoeffAt f 0‖ := by
            simpa [top_eq_univ] using hEq
    _ ≤ circleAverage (fun z : ℂ => log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _ ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          nlinarith [hCircleAvg_le]

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/--
For non-negative locally finite support, twice the ball radius gives enough log-weight to dominate
`log 2` times the mass in the ball (excluding the origin).
-/
theorem log_two_mul_massClosedBall₀_le_logCounting {D : locallyFinsupp E ℤ} (hDnonneg : 0 ≤ D)
    {R : ℝ} (hR : 1 ≤ R) :
    (log 2) * massClosedBall₀ D R ≤ logCounting D (2 * R) := by
  classical
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  set r : ℝ := 2 * R
  have hrpos : 0 < r := by dsimp [r]; nlinarith
  let Dr := toClosedBall r D
  have hDr_fin : Set.Finite Dr.support := Dr.finiteSupport (isCompact_closedBall (0 : E) |r|)
  let F : Finset E := hDr_fin.toFinset
  let SR : Finset E :=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset
  let S : Finset E := SR.filter fun z => z ≠ (0 : E)
  have hS_sub : S ⊆ F := by
    intro z hzS
    have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
    have hzR : z ∈ (toClosedBall R D).support := by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
        hz_mem_SR
    have hz_norm_le_R : ‖z‖ ≤ R := by
      have := norm_le_abs_of_mem_toClosedBall_support hzR
      simpa [abs_of_pos hR0] using this
    have hz_norm_le_r : ‖z‖ ≤ |r| := by
      have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
      simpa [abs_of_pos hrpos] using this
    have hzD : z ∈ D.support := mem_support_of_mem_toClosedBall_support hzR
    have : z ∈ Dr.support := by
      simpa [Dr] using
        mem_toClosedBall_support_of_mem_support_of_norm_le_abs (D := D) (r := r) hzD hz_norm_le_r
    exact hDr_fin.mem_toFinset.2 this
  have hlogCounting :
      logCounting D r
        = (F.sum fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) + (D 0 : ℝ) * log r := by
    have hsupp : Function.support (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) ⊆ F := by
      intro z hz
      have : Dr z ≠ 0 := by
        by_contra h0
        simp [Function.mem_support, h0] at hz
      have : z ∈ Dr.support := by simpa [Function.mem_support] using this
      exact hDr_fin.mem_toFinset.2 this
    simp [logCounting, Dr, r,
      finsum_eq_sum_of_support_subset (f := fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) (s := F) hsupp]
  have hsum_le :
      (log 2) * (S.sum fun z => (D z : ℝ))
        ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := by
    have hterm_nonneg : ∀ z ∈ F, 0 ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzF
      have hz_sup : z ∈ Dr.support := hDr_fin.mem_toFinset.1 hzF
      have hDz : 0 ≤ Dr z := by
        have hDz' : 0 ≤ D z := hDnonneg z
        have hDrz : Dr z = D z :=
          toClosedBall_eval_eq_of_norm_le_abs (norm_le_abs_of_mem_toClosedBall_support hz_sup)
        simpa [hDrz] using hDz'
      have hlog : 0 ≤ log (r * ‖z‖⁻¹) := by
        have hzle : ‖z‖ ≤ r := by
          have hnorm := norm_le_abs_of_mem_toClosedBall_support hz_sup
          simpa [abs_of_pos hrpos] using hnorm
        exact log_nonneg_mul_inv_norm_of_norm_le hzle
      exact mul_nonneg (by exact_mod_cast hDz) hlog
    have hsumSF :
        S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹))
          ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (by
        intro z hzF _; exact hterm_nonneg z hzF)
    have hterm_ge : ∀ z ∈ S, (log 2) * (D z : ℝ) ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzS
      have hz0 : z ≠ (0 : E) := (Finset.mem_filter.1 hzS).2
      have hz_norm_le_R : ‖z‖ ≤ R := by
        have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
        have hzRsup : z ∈ (toClosedBall R D).support := by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
            hz_mem_SR
        have hnorm := norm_le_abs_of_mem_toClosedBall_support hzRsup
        simpa [abs_of_pos hR0] using hnorm
      have hlog_le : log 2 ≤ log (r * ‖z‖⁻¹) := by
        simpa [r] using log_two_le_log_two_mul_mul_inv_norm_of_norm_le hz0 hz_norm_le_R
      have hDz_nonneg : 0 ≤ D z := hDnonneg z
      have hz_in_ballr : z ∈ closedBall (0 : E) |r| := by
        have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
        simpa [mem_closedBall, dist_zero_right, abs_of_pos hrpos] using this
      have hDrz : Dr z = D z := by
        have hz_norm_le : ‖z‖ ≤ |r| := by
          simpa [mem_closedBall, dist_zero_right] using hz_in_ballr
        simpa [Dr] using toClosedBall_eval_eq_of_norm_le_abs (D := D) (r := r) (z := z) hz_norm_le
      have : (log 2) * (D z : ℝ) ≤ (log (r * ‖z‖⁻¹)) * (D z : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le (by exact_mod_cast hDz_nonneg)
      simpa [hDrz, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (log 2) * (S.sum fun z => (D z : ℝ))
          = S.sum (fun z => (log 2) * (D z : ℝ)) := by simp [Finset.mul_sum]
      _ ≤ S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
        Finset.sum_le_sum fun z hz => hterm_ge z hz
      _ ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := hsumSF
  have hcenter_nonneg : 0 ≤ (D 0 : ℝ) * log r := by
    have hD0 : 0 ≤ D 0 := hDnonneg 0
    have hlogr : 0 ≤ log r := log_nonneg (by nlinarith [hR])
    exact mul_nonneg (by exact_mod_cast hD0) hlogr
  have : (log 2) * (S.sum fun z => (D z : ℝ)) ≤ logCounting D r := by
    rw [hlogCounting]
    nlinarith [hsum_le, hcenter_nonneg]
  simpa [massClosedBall₀, r, S, SR] using this

theorem massClosedBall₀_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
      ≤ (C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  have hlog2pos : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlow :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ logCounting (divisor f (Set.univ : Set ℂ)) (2 * R) :=
    log_two_mul_massClosedBall₀_le_logCounting
      (D := divisor f (Set.univ : Set ℂ))
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have hupp :
      logCounting (divisor f (Set.univ : Set ℂ)) (2 * R)
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have h2R0 : 0 < 2 * R := by nlinarith [hR0]
    simpa using logCounting_divisor_le_of_log_growth (f := f) (ρ := ρ) (C := C) hf hC
      (R := 2 * R) h2R0
  have hmul :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    hlow.trans hupp
  have hmul' :
      massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R * log 2
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  exact (le_div_iff₀ hlog2pos).2 hmul'

end Function.locallyFinsuppWithin

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Divisors of holomorphic functions

Holomorphic functions on `ℂ` have non-negative divisors, since zeros contribute non-negative
multiplicity and poles cannot occur.

## Main results

* `Differentiable.divisor_nonneg` : the divisor of an entire function is non-negative
-/

@[expose] section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The divisor of an entire function is non-negative. -/
theorem Differentiable.divisor_nonneg {f : ℂ → E} (hf : Differentiable ℂ f) :
    0 ≤ MeromorphicOn.divisor f (univ : Set ℂ) :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Dyadic estimates from logarithms

This file records elementary estimates for dyadic radii selected by `⌊logb 2 x⌋₊`.
The estimates are used to decompose growth bounds into summable geometric shells.
-/

@[expose] section

noncomputable section

open scoped BigOperators
open Filter

namespace Real

/-- The dyadic lower endpoint associated to `⌊log₂ x⌋` is at most `x`, for `1 ≤ x`. -/
lemma two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have hfloor_le : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := by
    simpa using (Nat.floor_le hlog_nonneg)
  exact (Real.le_logb_iff_rpow_le (b := (2 : ℝ))
    (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hfloor_le

/-- `x` lies below the next dyadic endpoint after `⌊log₂ x⌋`, for `1 ≤ x`. -/
lemma lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 1 ≤ x) :
    x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlt : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
    simpa using (Nat.lt_floor_add_one (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
    (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hlt

/-- If `k = ⌊log₂ (x / r₀)⌋`, then `r₀ * 2^k` is a lower dyadic bound for `x`. -/
lemma dyadicShell_lower_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hle : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := by
    have := Real.two_pow_floor_logb_le (x := x / r0) hx1
    simpa [hk] using this
  have := mul_le_mul_of_nonneg_left hle hr0.le
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  simpa [mul_assoc, hxEq] using this

/-- If `k = ⌊log₂ (x / r₀)⌋`, then `x` is bounded by the next dyadic endpoint. -/
lemma dyadicShell_upper_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hlt : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have := Real.lt_two_pow_floor_logb_add_one (x := x / r0) hx1
    simpa [hk] using this
  have := mul_lt_mul_of_pos_left hlt hr0
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  exact le_of_lt (by simpa [mul_assoc, hxEq] using this)

/-- Some dyadic scale is beyond any prescribed real bound. -/
lemma exists_nat_le_two_pow (A : ℝ) :
    ∃ k0 : ℕ, ∀ n ≥ k0, A ≤ (2 : ℝ) ^ n := by
  have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
  exact eventually_atTop.1 ((tendsto_atTop.1 htend) A)

/-- Once the dyadic scale is past `r₀⁻¹`, the upper endpoint `r₀ 2^(k+1)` is at least `1`. -/
lemma one_le_dyadicRadius_succ_of_inv_le_two_pow
    {r0 : ℝ} {k0 kk : ℕ} (hr0 : 0 < r0)
    (hk0 : ∀ n ≥ k0, (1 / r0 : ℝ) ≤ (2 : ℝ) ^ n) (hkk : k0 ≤ kk + 1) :
    (1 : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hpow_nat : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ (kk + 1) := hk0 (kk + 1) hkk
  have hpow_rpow : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ ((kk : ℝ) + 1) := by
    have hcast : (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ (kk + 1) := by
      calc
        (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ ((kk + 1 : ℕ) : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
        _ = (2 : ℝ) ^ (kk + 1) := by
          simpa using (Real.rpow_natCast (2 : ℝ) (kk + 1))
    simpa [hcast] using hpow_nat
  have : (r0 * (1 / r0) : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hpow_rpow hr0.le
  simpa [one_div, hr0ne, mul_assoc] using this

/-- A dyadic radius `r₀ 2^(k+1)` gives polynomial growth bounded by a geometric term. -/
lemma one_add_abs_two_mul_dyadicRadius_rpow_le {r0 ρ : ℝ} (k : ℕ)
    (hr0 : 0 < r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
      ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hRk' : |2 * Rk| = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
    have hnonneg : 0 ≤ (2 : ℝ) * Rk := by
      have : 0 ≤ Rk := by
        dsimp [Rk]
        exact mul_nonneg hr0.le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      nlinarith
    have hmul : (2 : ℝ) * Rk = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp [Rk]
      calc
        (2 : ℝ) * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))
            = (2 * r0) * (2 : ℝ) ^ ((k : ℝ) + 1) := by ring
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ)) := by
              simp [Real.rpow_add, mul_assoc]
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * 2) := by simp [Real.rpow_one]
        _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by ring
    calc
      |2 * Rk| = 2 * Rk := abs_of_nonneg hnonneg
      _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := hmul
  have hbase :
      (1 + |2 * Rk|) ≤ (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
        simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
      simpa [Real.rpow_natCast] using this
    have habs :
        1 + |2 * Rk| ≤ (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      rw [hRk']
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        (add_le_add_right h1 ((4 * r0) * (2 : ℝ) ^ (k : ℝ)))
    have hfac :
        (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ)
          = (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      ring
    exact habs.trans (le_of_eq hfac)
  have hRnonneg : 0 ≤ (1 + |2 * Rk|) := by linarith [abs_nonneg (2 * Rk)]
  have :
      (1 + |2 * Rk|) ^ ρ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ :=
    Real.rpow_le_rpow hRnonneg hbase hρ
  have hsplit :
      ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ
        = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := by
    have h1 : 0 ≤ (1 + 4 * r0) := by nlinarith [hr0.le]
    have h2 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    simpa using (Real.mul_rpow h1 h2 (z := ρ))
  have hpow : ((2 : ℝ) ^ (k : ℝ)) ^ ρ = ((2 : ℝ) ^ ρ) ^ k := by
    have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
    calc
      ((2 : ℝ) ^ (k : ℝ)) ^ ρ = (2 : ℝ) ^ ((k : ℝ) * ρ) := by
        simp [Real.rpow_mul]
      _ = ((2 : ℝ) ^ ρ) ^ (k : ℝ) := by
        simpa [mul_comm] using
          (Real.rpow_mul (x := (2 : ℝ)) (y := ρ) (z := (k : ℝ)) h2nonneg)
      _ = ((2 : ℝ) ^ ρ) ^ k := by
        simp [Real.rpow_natCast]
  calc
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
        = (1 + |2 * Rk|) ^ ρ := by rfl
    _ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ := this
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := hsplit
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      simpa [mul_assoc] using congrArg (fun t => (1 + 4 * r0) ^ ρ * t) hpow

/-- A finite shell whose radii are bounded below contributes at most
`card * lower_radius⁻¹ ^ τ` to the inverse-power sum. -/
lemma tsum_inv_rpow_le_card_mul_of_lower_bound {α : Type*} [Fintype α] {a : α → ℝ}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (ha_nonneg : ∀ x, 0 ≤ a x)
    (ha_lower : ∀ x, R ≤ a x) :
    (∑' x : α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ) := by
  have hsum_le :
      (∑ x : α, (a x)⁻¹ ^ τ) ≤ ∑ _x : α, R⁻¹ ^ τ := by
    refine Finset.sum_le_sum ?_
    intro x _hx
    have hinv : (a x)⁻¹ ≤ R⁻¹ := by
      simpa using (inv_anti₀ hR (ha_lower x))
    exact Real.rpow_le_rpow (inv_nonneg.2 (ha_nonneg x)) hinv hτ.le
  simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_le

/-- Inverse powers of dyadic radii split into the initial radius and a geometric factor. -/
lemma inv_dyadicRadius_rpow_eq (r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
      (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  calc
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0 * (2 : ℝ) ^ (k : ℝ)) ^ (-τ) := by
      simpa using (Real.rpow_neg_eq_inv_rpow (r0 * (2 : ℝ) ^ (k : ℝ)) τ).symm
    _ = r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
      simpa using (Real.mul_rpow hr0 h2k_nonneg (z := -τ))
    _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
      have hr0' : r0 ^ (-τ) = (r0⁻¹ : ℝ) ^ τ := by
        simp [Real.rpow_neg_eq_inv_rpow]
      have h2' : ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = ((2 : ℝ) ^ (-τ)) ^ k := by
        have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
        calc
          ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = (2 : ℝ) ^ ((k : ℝ) * (-τ)) := by
            exact (Real.rpow_mul (x := (2 : ℝ)) (y := (k : ℝ)) (z := -τ)
              h2nonneg).symm
          _ = (2 : ℝ) ^ ((-τ) * (k : ℝ)) := by ring_nf
          _ = ((2 : ℝ) ^ (-τ)) ^ (k : ℝ) := by
            exact Real.rpow_mul (x := (2 : ℝ)) (y := -τ) (z := (k : ℝ)) h2nonneg
          _ = ((2 : ℝ) ^ (-τ)) ^ k := by
            simp [Real.rpow_natCast]
      calc
        r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ))
            = (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
              rw [hr0']
        _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
              rw [h2']

lemma two_rpow_sub_eq_mul_neg (ρ τ : ℝ) :
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  calc
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ (ρ + (-τ)) := by ring_nf
    _ = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
      simp [Real.rpow_add h2pos]

lemma two_rpow_sub_pow_eq_mul_pow (ρ τ : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (ρ - τ)) ^ k =
      ((2 : ℝ) ^ ρ) ^ k * (((2 : ℝ) ^ (-τ)) ^ k) := by
  simp [two_rpow_sub_eq_mul_neg, mul_pow]

lemma dyadic_growth_inv_term_eq (C L M r0 ρ τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
        ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      = (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k := by
  have hrk_inv :
      (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (-τ)) ^ k) :=
    inv_dyadicRadius_rpow_eq r0 τ k hr0
  rw [hrk_inv, two_rpow_sub_pow_eq_mul_pow]
  ac_rfl

lemma dyadic_trailing_inv_term_le (C L r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (C / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      ≤ (((C / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [inv_dyadicRadius_rpow_eq r0 τ k hr0]
  have hcoeff : C / L ≤ C / L + 1 := by linarith
  have hr0Inv_nonneg : 0 ≤ (r0⁻¹ : ℝ) ^ τ :=
    Real.rpow_nonneg (inv_nonneg.2 hr0) _
  have hmul :
      (C / L) * ((r0⁻¹ : ℝ) ^ τ)
        ≤ ((C / L) + 1) * ((r0⁻¹ : ℝ) ^ τ) :=
    mul_le_mul_of_nonneg_right hcoeff hr0Inv_nonneg
  have hqpow_nonneg : 0 ≤ ((2 : ℝ) ^ (-τ)) ^ k :=
    pow_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) _
  have := mul_le_mul_of_nonneg_right hmul hqpow_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

lemma dyadic_growth_mass_mul_inv_le_geometric {C L M X T Ctrail r0 ρ τ : ℝ} {k : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hr0 : 0 ≤ r0)
    (hX : X ≤ M * ((2 : ℝ) ^ ρ) ^ k)
    (hT : T ≤ ((C * X + Ctrail) / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k
        + (((Ctrail / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  have hmul : C * X ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) :=
    mul_le_mul_of_nonneg_left hX hC
  have hnum : C * X + Ctrail ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail :=
    add_le_add hmul le_rfl
  have hdiv :
      (C * X + Ctrail) / L ≤ (C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L :=
    div_le_div_of_nonneg_right hnum hL.le
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (k : ℝ))
  have hrk_nonneg : 0 ≤ r0 * (2 : ℝ) ^ (k : ℝ) :=
    mul_nonneg hr0 h2k_nonneg
  have hfactor_nonneg : 0 ≤ ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ) :=
    Real.rpow_nonneg (inv_nonneg.2 hrk_nonneg) τ
  have hmul' :=
    mul_le_mul_of_nonneg_right hdiv hfactor_nonneg
  have hdecomp :
      ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) *
          ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
        =
        ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) := by
    let Y : ℝ := (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ
    have :
        ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) * Y
          = ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) * Y
            + ((Ctrail / L) * Y) := by
      ring
    simpa [Y]
  have hpre :
      T ≤ ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :=
    hT.trans (hmul'.trans_eq hdecomp)
  have hA := le_of_eq (dyadic_growth_inv_term_eq C L M r0 ρ τ k hr0)
  have hB := dyadic_trailing_inv_term_le Ctrail L r0 τ k hr0
  exact hpre.trans (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using add_le_add hA hB)

lemma two_geometric_shift_add (A B q qσ : ℝ) (k k0 : ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0)
      = (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k := by
  rw [pow_add, pow_add]
  ac_rfl

end Real

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Divisor summability from logarithmic growth

Dyadic shell summability for the zero divisor of an entire function with a logarithmic growth
bound. This is the zero-counting input for Tao's finite-order Hadamard theorem, not the
factorization conclusion itself.  It is step 1 of the intrinsic Hadamard pipeline
(`divisorCanonicalProduct`, `hadamard_factorization_of_growth`, `hadamard_factorization_of_order`).

## Main results

* `divisorMassClosedBall₀_le_of_growth` : zero mass in a ball is `O((1 + R)^ρ)` under
  log-growth of order `ρ`
* `summable_norm_inv_pow_divisorZeroIndex₀_of_growth` : growth implies convergence of the
  canonical product
* `jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff` : Hadamard alias for Jensen's
  formula (see also
  `Function.locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const_of_differentiable`)

Jensen's formula and log-counting growth bounds live in
`Analysis.Complex.ValueDistribution.LogCounting`.

Tao Notes 1 enters here through Theorem 2 (Jensen's formula), Proposition 8 (zero counting from
growth), and the convergence input corresponding to Exercise 19 for the genus `⌊ρ⌋` canonical
product.

## References

* [tao246bComplexAnalysis], Theorem 2 and Proposition 8 (disk formulation; compare
  `divisorMassClosedBall₀` and `logCounting`)
* [MR886677], §1 for disk automorphisms and disk canonical factors used in the counting background
* [boas1954] and [levin1980] for the Jensen/counting estimates feeding the classical Hadamard
  product theorem
-/

@[expose] section

noncomputable section

open Filter Topology Set Complex
open scoped BigOperators Topology

namespace Complex.Hadamard

/-!
### Lindelöf summability

A bound on `log (1 + ‖f z‖)` controls `logCounting` of the divisor and yields summability of
`‖a‖⁻¹^(m+1)` for the divisor-indexed canonical product.
-/

open scoped Real

/-- The total multiplicity of the nonzero divisor of `f` in the closed ball of radius `R`. -/
noncomputable def divisorMassClosedBall₀ (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Function.locallyFinsuppWithin.massClosedBall₀ (MeromorphicOn.divisor f (Set.univ : Set ℂ)) R



lemma divisorMassClosedBall₀_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    {R : ℝ} (hR : 1 ≤ R) :
    divisorMassClosedBall₀ f R
      ≤ (C * (1 + |2 * R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
          Real.log 2 := by
  simpa [divisorMassClosedBall₀] using
    (Function.locallyFinsuppWithin.massClosedBall₀_divisor_le_of_log_growth
      (f := f) (ρ := ρ) (C := C) hf hC hR)


lemma exists_r0_le_norm_divisorZeroIndex₀_val {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
  classical
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  have hzero : ∀ p : divisorZeroIndex₀ f U, f (divisorZeroIndex₀_val p) = 0 := by
    intro p
    set z : ℂ := divisorZeroIndex₀_val p
    have hneTop : meromorphicOrderAt f z ≠ ⊤ := by
      have hzAnal : AnalyticAt ℂ f z := hf.analyticAt z
      have hzA : analyticOrderAt f z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := z)
      intro htop
      have hm : meromorphicOrderAt f z = (analyticOrderAt f z).map (↑) :=
        hzAnal.meromorphicOrderAt_eq (𝕜 := ℂ)
      cases h : analyticOrderAt f z with
      | top =>
          exact hzA (by simp [h])
      | coe n =>
          have : (analyticOrderAt f z).map (↑) ≠ (⊤ : WithTop ℤ) := by
            simp [h]
          exact this (by simpa [hm] using htop)
    have hmon : MeromorphicOn f U := by
      intro w hw; exact (hf.analyticAt w).meromorphicAt
    have hdiv : MeromorphicOn.divisor f U z = (meromorphicOrderAt f z).untop₀ := by
      simpa [U] using (MeromorphicOn.divisor_apply (f := f) (U := U) (z := z) hmon (by aesop))
    have hDz : MeromorphicOn.divisor f U z ≠ 0 := by
      have hzsup : z ∈ (MeromorphicOn.divisor f U).support := by
        simp [z]
      simpa [Function.mem_support] using hzsup
    have hposZ : (0 : ℤ) < (meromorphicOrderAt f z).untop₀ := by
      have hge0 : 0 ≤ (meromorphicOrderAt f z).untop₀ := by
        have : 0 ≤ MeromorphicOn.divisor f U z := by
          simpa [D, U, z] using hDnonneg z
        simpa [hdiv] using this
      have hne0 : (meromorphicOrderAt f z).untop₀ ≠ 0 := by
        simpa [hdiv] using hDz
      exact lt_of_le_of_ne hge0 (by simpa [eq_comm] using hne0)
    have hpos : (0 : WithTop ℤ) < meromorphicOrderAt f z := by
      have : (0 : WithTop ℤ) < ((meromorphicOrderAt f z).untop₀ : WithTop ℤ) :=
        WithTop.coe_lt_coe.2 hposZ
      simpa [WithTop.coe_untop₀_of_ne_top hneTop] using this
    have htend0 : Tendsto f (𝓝[≠] z) (𝓝 (0 : ℂ)) :=
      tendsto_zero_of_meromorphicOrderAt_pos (f := f) (x := z) hpos
    have hcontz : ContinuousAt f z := (hf z).continuousAt
    have htendz : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
      (hcontz.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    exact tendsto_nhds_unique htendz htend0
  by_cases h0 : f 0 = 0
  · have hD0 : D 0 ≠ 0 := by
      have hmero0 : MeromorphicAt f (0 : ℂ) := (hf.analyticAt 0).meromorphicAt
      have hneTop0 : meromorphicOrderAt f (0 : ℂ) ≠ ⊤ := by
        have hA0 : analyticOrderAt f (0 : ℂ) ≠ ⊤ :=
          analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := 0)
        intro htop
        have hm : meromorphicOrderAt f (0 : ℂ) = (analyticOrderAt f (0 : ℂ)).map (↑) :=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜 := ℂ)
        cases h : analyticOrderAt f (0 : ℂ) with
        | top => exact absurd h hA0
        | coe n =>
            have : (analyticOrderAt f (0 : ℂ)).map (↑) ≠ (⊤ : WithTop ℤ) := by
              simp [h]
            exact this (by simpa [hm] using htop)
      have htend0 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
        have : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [h0] using hcont0.tendsto
        exact this.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))
      have hpos0 : (0 : WithTop ℤ) < meromorphicOrderAt f (0 : ℂ) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos hmero0).1 htend0
      have hpos0' : (0 : ℤ) < (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have : (0 : WithTop ℤ) < ((meromorphicOrderAt f (0 : ℂ)).untop₀ : WithTop ℤ) := by
          simpa [WithTop.coe_untop₀_of_ne_top hneTop0] using hpos0
        simpa using (WithTop.coe_lt_coe.1 this)
      have hdiv0 : D 0 = (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have hmon : MeromorphicOn f U := by
          intro w hw; exact (hf.analyticAt w).meromorphicAt
        simpa [D, U] using
          (MeromorphicOn.divisor_apply (f := f) (U := U) (z := (0 : ℂ))
            hmon (by aesop))
      exact by
        have : (meromorphicOrderAt f (0 : ℂ)).untop₀ ≠ 0 := ne_of_gt hpos0'
        simpa [hdiv0] using this
    have hmem0 : (0 : ℂ) ∈ D.support := by
      simp [Function.mem_support, hD0]
    have hdisc : IsDiscrete D.support := by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete hdisc hmem0 with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have hp : divisorZeroIndex₀_val p ∈ D.support := by
      simp [D, divisorZeroIndex₀_val_mem_divisor_support (f := f) (U := U) p]
    have hnotBall : divisorZeroIndex₀_val p ∉ Metric.ball (0 : ℂ) r0 := by
      intro hball
      have : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 ∩ D.support := ⟨hball, hp⟩
      have : divisorZeroIndex₀_val p ∈ ({(0 : ℂ)} : Set ℂ) := by simp [hr0] at this
      have : divisorZeroIndex₀_val p = 0 := by simp [Set.mem_singleton_iff] at this
      exact (divisorZeroIndex₀_val_ne_zero p) this
    have : r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
      have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
        intro hlt
        exact hnotBall (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      exact le_of_not_gt this
    exact this
  · have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := hcont0.eventually_ne h0
    rcases Metric.mem_nhds_iff.1 hne with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
      intro hlt
      have hzball : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have : f (divisorZeroIndex₀_val p) ≠ 0 := hr0 hzball
      exact this (hzero p)
    exact le_of_not_gt this

/-!
### Dyadic-shell summability for divisor-indexed zeros
-/

open scoped BigOperators

/-- The number of divisor indices in a closed ball is bounded by the divisor mass there. -/
lemma card_ball_le_divisorMassClosedBall₀
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    (Nat.card {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
      ≤ divisorMassClosedBall₀ f R := by
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have :
      Fintype {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
    have : Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
      have : Metric.closedBall (0 : ℂ) R ⊆ U := by simp [U]
      simpa using (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) (B := R) this)
    exact Fintype.ofFinite _
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  let SR : Finset ℂ :=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0 : ℂ) |R|)).toFinset
  let S : Finset ℂ := SR.filter fun z : ℂ => z ≠ 0
  let T : Type :=
    Σ z : S, Fin (Int.toNat (D z.1))
  let φ :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} → T := fun p =>
    let z0 : ℂ := divisorZeroIndex₀_val p.1
    have hz0_memSR : z0 ∈ SR := by
      have hz0_norm : ‖z0‖ ≤ |R| := by
        have : ‖z0‖ ≤ R := p.2
        simpa [abs_of_pos hR] using this
      have hz0_support : z0 ∈ (Function.locallyFinsuppWithin.toClosedBall R D).support := by
        have hz0_suppD : z0 ∈ D.support := by
          simp [z0, D]
        exact Function.locallyFinsuppWithin.mem_toClosedBall_support_of_mem_support_of_norm_le_abs
          hz0_suppD hz0_norm
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0 : ℂ) |R|))).2 hz0_support
    have hz0_ne0 : z0 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
    have hz0_memS : z0 ∈ S := Finset.mem_filter.2 ⟨hz0_memSR, hz0_ne0⟩
    ⟨⟨z0, hz0_memS⟩, by
        simpa [z0, divisorZeroIndex₀_val, D] using p.1.1.2⟩
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hσ := (Sigma.mk.inj_iff).1 hpq
    have hzS : (φ p).1 = (φ q).1 := hσ.1
    have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := by
      simpa [φ] using congrArg Subtype.val hzS
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have hcard_le :
      Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} ≤ Fintype.card T :=
    Fintype.card_le_of_injective φ hφ_inj
  have hT_card :
      (Fintype.card T : ℝ) =
        (S.sum fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
    have hNat :
        Fintype.card T = ∑ z : S, Int.toNat (D z.1) := by
      have h1 :
          Fintype.card T = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1))) := by
        change Fintype.card (Sigma (fun z : S => Fin (Int.toNat (D z.1))))
            = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι := S) (α := fun z : S => Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR :
        (Fintype.card T : ℝ) = ∑ z : S, (Int.toNat (D z.1) : ℝ) := by
      exact_mod_cast hNat
    have hR' :
        (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := hR'
      _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
            simpa using (Finset.sum_attach (s := S) (f := fun z : ℂ => (Int.toNat (D z) : ℝ)))
  have htoNat_le : ∀ z ∈ S, (Int.toNat (D z) : ℝ) ≤ (D z : ℝ) := by
    intro z hz
    have hDz_nonneg : 0 ≤ D z := by simpa [D] using hDnonneg z
    have hEqZ : ((Int.toNat (D z) : ℕ) : ℤ) = D z := by
      simpa using (Int.toNat_of_nonneg hDz_nonneg)
    have hEqR : (Int.toNat (D z) : ℝ) = (D z : ℝ) := by
      exact_mod_cast hEqZ
    exact le_of_eq hEqR
  calc
    (Nat.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
        = (Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ) := by
          simp [Nat.card_eq_fintype_card]
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast hcard_le
    _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := hT_card
    _ ≤ S.sum (fun z : ℂ => (D z : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro z hz
      exact htoNat_le z hz
    _ = divisorMassClosedBall₀ f R := by
      rfl

/-- A finite family of divisor indices contained in a closed ball has cardinality bounded by the
divisor mass of that ball. -/
lemma card_subtype_le_divisorMassClosedBall₀_of_norm_le
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ))} [Fintype s]
    {R : ℝ} (hR : 0 < R) (hs : ∀ p : s, ‖divisorZeroIndex₀_val p.1‖ ≤ R) :
    (Fintype.card s : ℝ) ≤ divisorMassClosedBall₀ f R := by
  let Aball : Type :=
    {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R}
  have : Fintype Aball := by
    have : Finite Aball := by
      have : Metric.closedBall (0 : ℂ) R ⊆ (Set.univ : Set ℂ) := by simp
      simpa [Aball] using
        (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := (Set.univ : Set ℂ))
          (B := R) this)
    exact Fintype.ofFinite _
  have hinj : Function.Injective (fun p : s => (⟨p.1, hs p⟩ : Aball)) := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun x : Aball => x.1) hpq
  have hcard_le : Fintype.card s ≤ Fintype.card Aball :=
    Fintype.card_le_of_injective _ hinj
  have hAball : (Nat.card Aball : ℝ) ≤ divisorMassClosedBall₀ f R := by
    simpa [Aball] using card_ball_le_divisorMassClosedBall₀ (f := f) hf hR
  calc
    (Fintype.card s : ℝ) ≤ (Fintype.card Aball : ℝ) := by exact_mod_cast hcard_le
    _ = (Nat.card Aball : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ divisorMassClosedBall₀ f R := hAball

lemma divisorZeroIndex₀_dyadicShell_upper_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  exact Real.dyadicShell_upper_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp

lemma divisorZeroIndex₀_dyadicShell_lower_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ ‖divisorZeroIndex₀_val p‖ := by
  exact Real.dyadicShell_lower_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp

lemma finite_divisorZeroIndex₀_dyadicShell
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
      ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} : Set _).Finite := by
  have hsub :
      {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} ⊆
        {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
          ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} := by
    intro p hp
    exact divisorZeroIndex₀_dyadicShell_upper_bound hr0pos hr0 hp
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} : Set _).Finite := by
    have :
        Metric.closedBall (0 : ℂ) (r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) ⊆
          (Set.univ : Set ℂ) := by
      simp
    simpa using
      (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
        (B := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) this)
  exact hfin.subset hsub

lemma tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
    {f : ℂ → ℂ} {ρ τ r0 Cgrow : ℝ}
    (hρ : 0 ≤ ρ) (hτpos : 0 < τ) (hf : Differentiable ℂ f)
    (hCgrow_pos : 0 < Cgrow)
    (hCgrow : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ Cgrow * (1 + ‖z‖) ^ ρ)
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) (hk_ge_one : 1 ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) :
    let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
      fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
    let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | kfun p = k}
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ k + B * qσ ^ k := by
  classical
  intro kfun S Ctrail A B q qσ
  let rk : ℝ := r0 * (2 : ℝ) ^ (k : ℝ)
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hrk_pos : 0 < rk := mul_pos hr0pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hrk0 : 0 ≤ rk := le_of_lt hrk_pos
  have : Finite S := by
    simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
      (f := f) hr0pos hr0 k).to_subtype
  have : Fintype S := Fintype.ofFinite S
  have hk_upper : ∀ p : S, ‖divisorZeroIndex₀_val p.1‖ ≤ Rk := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [Rk, kfun] using
      divisorZeroIndex₀_dyadicShell_upper_bound (f := f) hr0pos hr0 hk'
  have hk_lower : ∀ p : S, rk ≤ ‖divisorZeroIndex₀_val p.1‖ := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [rk, kfun] using
      divisorZeroIndex₀_dyadicShell_lower_bound (f := f) hr0pos hr0 hk'
  have htsum_le :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ (Fintype.card S : ℝ) * (rk⁻¹ ^ τ) := by
    exact Real.tsum_inv_rpow_le_card_mul_of_lower_bound
      (a := fun p : S => ‖divisorZeroIndex₀_val p.1‖)
      hrk_pos hτpos (fun _ => norm_nonneg _) hk_lower
  have hmass_le_growth :
      divisorMassClosedBall₀ f Rk
        ≤ (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) := by
    simpa [Ctrail, Rk] using
      (divisorMassClosedBall₀_le_of_growth (f := f) (ρ := ρ) (C := Cgrow) hf hCgrow
        (R := Rk) hk_ge_one)
  have hcard_le_mass :
      (Fintype.card S : ℝ) ≤ divisorMassClosedBall₀ f Rk := by
    have hRk_pos : 0 < Rk := lt_of_lt_of_le (by norm_num) hk_ge_one
    exact card_subtype_le_divisorMassClosedBall₀_of_norm_le (f := f) hf hRk_pos hk_upper
  have htsum' :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ ((Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2)) * (rk⁻¹ ^ τ) := by
    have hcard_le_growth :
        (Fintype.card S : ℝ) ≤
          (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) :=
      le_trans hcard_le_mass hmass_le_growth
    exact le_trans htsum_le <|
      mul_le_mul_of_nonneg_right hcard_le_growth (Real.rpow_nonneg (inv_nonneg.2 hrk0) τ)
  have hpow_bound :
      (1 + |2 * Rk|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
    simpa [Rk] using
      Real.one_add_abs_two_mul_dyadicRadius_rpow_le (r0 := r0) (ρ := ρ) k hr0pos hρ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simpa [A, B, q, qσ, rk, Ctrail, mul_assoc, mul_left_comm, mul_comm] using
    Real.dyadic_growth_mass_mul_inv_le_geometric
      (C := Cgrow) (L := Real.log 2) (M := (1 + 4 * r0) ^ ρ)
      (X := (1 + |2 * Rk|) ^ ρ)
      (T := ∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
      (Ctrail := Ctrail) (r0 := r0) (ρ := ρ) (τ := τ) (k := k)
      hlog2pos hCgrow_pos.le hr0pos.le hpow_bound
      (by simpa [rk] using htsum')

theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
  rcases hgrowth with ⟨Cgrow, hCgrow_pos, hCgrow⟩
  have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
  rcases exists_r0_le_norm_divisorZeroIndex₀_val (f := f) hf hnot with ⟨r0, hr0pos, hr0⟩
  have hr0ne : (r0 : ℝ) ≠ 0 := ne_of_gt hr0pos
  let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
    fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
  let S : ℕ → Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    fun k => {p | kfun p = k}
  have hS : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ∃! k : ℕ, p ∈ S k := by
    intro p
    refine ⟨kfun p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have hnonneg : 0 ≤ fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    intro p
    exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  have hSk_summable : ∀ k : ℕ, Summable fun p : S k => ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    intro k
    have : Finite (S k) := by
      simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
        (f := f) hr0pos hr0 k).to_subtype
    exact Summable.of_finite
  have hshell_summable :
      Summable fun k : ℕ => ∑' p : S k, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    have hq_nonneg : 0 ≤ q := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hq_lt_one : q < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (sub_neg.2 hτ)
    have hqσ_nonneg : 0 ≤ qσ := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hqσ_lt_one : qσ < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (by simpa using (neg_neg_of_pos hτpos))
    have hgeom_q : Summable (fun k : ℕ => q ^ k) :=
      summable_geometric_of_lt_one hq_nonneg hq_lt_one
    have hgeom_qσ : Summable (fun k : ℕ => qσ ^ k) :=
      summable_geometric_of_lt_one hqσ_nonneg hqσ_lt_one
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    rcases Real.exists_nat_le_two_pow (1 / r0) with ⟨k0, hk0⟩
    let A0 : ℝ := A * q ^ k0
    let B0 : ℝ := B * qσ ^ k0
    have hmajor : Summable (fun k : ℕ => A0 * q ^ k + B0 * qσ ^ k) :=
      (hgeom_q.mul_left A0).add (hgeom_qσ.mul_left B0)
    have hshell_summable_shift :
        Summable fun k : ℕ => ∑' p : S (k + k0), ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
      refine hmajor.of_nonneg_of_le
        (fun k => by
          have : ∀ p : S (k + k0), 0 ≤ ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
            intro p; exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
          exact tsum_nonneg this)
        (fun k => by
          let kk : ℕ := k + k0
          let Rk : ℝ := r0 * (2 : ℝ) ^ ((kk : ℝ) + 1)
          have hRk_ge_one : (1 : ℝ) ≤ Rk := by
            have hkk : k0 ≤ kk + 1 := by
              simp [kk, Nat.add_assoc, Nat.add_comm]
            simpa [Rk] using
              Real.one_le_dyadicRadius_succ_of_inv_le_two_pow hr0pos hk0 hkk
          have hmain :
              (∑' p : S kk, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ kk + B * qσ ^ kk := by
            simpa [S, kfun, Ctrail, A, B, q, qσ] using
              tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
                (f := f) (ρ := ρ) (τ := τ) hρ hτpos hf hCgrow_pos hCgrow hr0pos hr0 kk hRk_ge_one
          have : A * q ^ kk + B * qσ ^ kk = A0 * q ^ k + B0 * qσ ^ k := by
            simpa [A0, B0, kk] using Real.two_geometric_shift_add A B q qσ k k0
          simpa [kk] using (hmain.trans_eq this)
        )
    exact (summable_nat_add_iff k0).1 hshell_summable_shift
  have hpart :=
    (summable_partition (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) hnonneg (s := S) hS)
  exact (hpart.2 ⟨hSk_summable, hshell_summable⟩)

/-- Natural-power form of the divisor summability theorem. -/
theorem summable_norm_inv_pow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  have hτ : ρ < (Nat.floor ρ + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (a := ρ))
  have hs :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
      (τ := (Nat.floor ρ + 1 : ℝ)) hρ hτ hf hnot hgrowth
  exact hs.congr fun p => by
    have hcast : ((Nat.floor ρ : ℝ) + 1) = ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      norm_num
    rw [hcast, Real.rpow_natCast]

end Complex.Hadamard

end
end

section
/-
Copied from PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
released under Apache 2.0 license as described in the file Vendor/PNT/LICENSE.
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Maximum-modulus bounds on disks

This file records a disk bound from a boundary bound on the sphere, in the form needed by
growth estimates for holomorphic functions.
-/

@[expose] section

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- If `f` is holomorphic on the disk `‖·‖ < r` and bounded by `C` on the circle `‖·‖ = r`, then
`‖f z‖ ≤ C` for every `z` in the disk. -/
theorem norm_le_of_mem_ball_of_forall_sphere_norm_le {f : ℂ → F} {r C : ℝ} {z : ℂ}
    (hd : Differentiable ℂ f) (hrpos : 0 < r)
    (hz : z ∈ Metric.ball (0 : ℂ) r) (hsphere : ∀ u : ℂ, ‖u‖ = r → ‖f u‖ ≤ C) :
    ‖f z‖ ≤ C := by
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  have hfront : ∀ u ∈ frontier U, ‖f u‖ ≤ C := by
    intro u hu
    have hur : ‖u‖ = r := by
      have hfront' : frontier (Metric.ball (0 : ℂ) r) = Metric.sphere (0 : ℂ) r := by
        simpa using (frontier_ball (x := (0 : ℂ)) (r := r) (ne_of_gt hrpos))
      have : u ∈ Metric.sphere (0 : ℂ) r := by simpa [U, hfront'] using hu
      simpa [Metric.mem_sphere, dist_zero_right] using this
    exact hsphere u hur
  exact norm_le_of_forall_mem_frontier_norm_le (f := f) (U := U) Metric.isBounded_ball
    hd.diffContOnCl hfront (subset_closure hz)

end Complex

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Cartan bounds for Hadamard factorization

Probabilistic-radius and averaging lemmas for the minimum-modulus step in the intrinsic Hadamard
pipeline. The basic pointwise input is

`log⁺ (1 / |1 - t|) ≤ √(2 / |1 - t|)`,

which majorizes the logarithmic singularity on dyadic intervals.

## References

* [tao246bComplexAnalysis] for the disk and averaging viewpoint
* [MR886677] for disk automorphisms and canonical factors on the unit disk
* [boas1954] and [levin1980] for the minimum-modulus estimates used in Hadamard factorization
-/

@[expose] section


namespace Complex
namespace CartanBound

open Real MeasureTheory intervalIntegral
open scoped Topology ENNReal

/-!
### Pointwise bound for the logarithmic singularity

Used as an integrable majorant when averaging `log⁺ (1 / |1 - t|)` on dyadic intervals.
-/

private lemma neg_log_le_sqrt_two_div {x : ℝ} (hx : 0 < x) (hxle : x ≤ 1) :
    -Real.log x ≤ Real.sqrt (2 / x) := by
  have hx0 : 0 ≤ x := le_of_lt hx
  have ht : 0 ≤ -Real.log x := by
    have : Real.log x ≤ 0 := Real.log_nonpos hx0 hxle
    linarith
  have hsq_div_two_le_exp : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.exp u - u ^ 2 / 2
    have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
      have : Continuous g := by fun_prop
      simpa using this.continuousOn
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
      intro u hu
      have : DifferentiableAt ℝ g u := by fun_prop
      exact this.differentiableWithinAt
    have hg'_nonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g u := by
      intro u hu
      have hu0 : 0 < u := by simpa [interior_Ici] using hu
      have hderiv : deriv g u = Real.exp u - u := by
        have hExp : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
        have hpow2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * u) u := by
          simpa using! ((hasDerivAt_id u).pow 2)
        have hpow2_div : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u := by
          simpa using (hpow2.div_const (2 : ℝ))
        have hG : HasDerivAt g (Real.exp u - u) u := by
          simpa [g] using! hExp.sub hpow2_div
        exact hG.deriv
      have hu_le : u ≤ Real.exp u := by
        have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
        exact (le_trans (le_add_of_nonneg_right (by norm_num)) h1)
      have : 0 ≤ Real.exp u - u := sub_nonneg.2 hu_le
      simpa [hderiv] using this
    have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (D := Set.Ici (0 : ℝ)) (hD := convex_Ici 0)
        hg_cont hg_diff hg'_nonneg
    have hg0 : g 0 = 1 := by simp [g]
    have hle : g 0 ≤ g t := hg_mono (by simp) (by simpa [Set.mem_Ici] using ht) ht
    have : (1 : ℝ) ≤ Real.exp t - t ^ 2 / 2 := by simpa [g, hg0] using hle
    linarith
  have hmain : (-Real.log x) ^ 2 / 2 ≤ Real.exp (-Real.log x) := hsq_div_two_le_exp ht
  have hexp : Real.exp (-Real.log x) = x⁻¹ := by simp [Real.exp_neg, Real.exp_log hx]
  have hsq2 : (-Real.log x) ^ 2 ≤ 2 * Real.exp (-Real.log x) := by nlinarith [hmain]
  have hsq' : (-Real.log x) ^ 2 ≤ 2 / x := by simpa [hexp, div_eq_mul_inv, mul_assoc] using hsq2
  have hy : 0 ≤ 2 / x := div_nonneg (by norm_num) (le_of_lt hx)
  exact (Real.le_sqrt ht hy).2 hsq'

lemma posLog_log_one_div_abs_one_sub_le_sqrt {t : ℝ} :
    Real.posLog (1 / |1 - t|) ≤ Real.sqrt (2 / |1 - t|) := by
  by_cases ht : |1 - t| ≤ 1
  · by_cases h0 : |1 - t| = 0
    · have : t = 1 := by
        have : 1 - t = 0 := by simpa [abs_eq_zero] using h0
        linarith
      subst this
      simp
    · have hpos : 0 < |1 - t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hle : -Real.log |1 - t| ≤ Real.sqrt (2 / |1 - t|) :=
        neg_log_le_sqrt_two_div (x := |1 - t|) hpos ht
      have hlog : Real.log (1 / |1 - t|) = -Real.log |1 - t| := by simp [Real.log_inv]
      have hnonneg : 0 ≤ Real.log (1 / |1 - t|) := by
        exact Real.log_nonneg ((one_le_div hpos).2 ht)
      have hmax : Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|) :=
        max_eq_right hnonneg
      calc
        Real.posLog (1 / |1 - t|) = Real.log (1 / |1 - t|) := hmax
        _ = -Real.log |1 - t| := hlog
        _ ≤ Real.sqrt (2 / |1 - t|) := hle
  · have hlt : 1 < |1 - t| := lt_of_not_ge ht
    have hle0 : Real.log (1 / |1 - t|) ≤ 0 := by
      have hpos : 0 < |1 - t| := lt_trans (by norm_num) hlt
      have : (1 / |1 - t| : ℝ) ≤ 1 := (div_le_one hpos).2 (le_of_lt hlt)
      exact le_trans (Real.log_le_log (by positivity) this) (by simp)
    have hmax : Real.posLog (1 / |1 - t|) = 0 := max_eq_left hle0
    have hrhs : 0 ≤ Real.sqrt (2 / |1 - t|) := by
      exact Real.sqrt_nonneg _
    rw [hmax]
    exact hrhs

/-! ### A radial majorant for the logarithmic singularity on a circle -/



/-! ### A coarse dyadic-interval bound for the singularity average -/

/-- The one-dimensional logarithmic singularity used in the Cartan/dyadic averaging argument. -/
noncomputable def φ (t : ℝ) : ℝ :=
  log⁺ (1 / |1 - t|)

lemma measurable_phi : Measurable φ := by
  unfold φ
  simpa [Real.posLog_def, Real.posLog] using
    (by fun_prop : Measurable fun t : ℝ => max 0 (Real.log (1 / |1 - t|)))

lemma phi_le_log_two_of_le_half {t : ℝ} (ht : t ≤ (1 / 2 : ℝ)) : φ t ≤ Real.log 2 := by
  have hnonneg : 0 ≤ (1 - t : ℝ) := by linarith
  have hden : (1 / 2 : ℝ) ≤ |1 - t| := by
    have : (1 / 2 : ℝ) ≤ (1 - t : ℝ) := by linarith
    simpa [abs_of_nonneg hnonneg] using this
  have hfrac : (1 / |1 - t| : ℝ) ≤ 2 := by
    have hhalfpos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have := one_div_le_one_div_of_le hhalfpos hden
    simpa [one_div, div_eq_mul_inv] using this
  have hposLog : log⁺ (1 / |1 - t|) ≤ log⁺ (2 : ℝ) :=
    Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) hfrac
  have habs : (1 : ℝ) ≤ |(2 : ℝ)| := by
    simp
  have hposLog2 : (log⁺ (2 : ℝ)) = Real.log 2 := by
    simpa using (Real.posLog_eq_log habs)
  simpa [φ, hposLog2] using hposLog

lemma phi_eq_zero_of_one_le_abs_one_sub {t : ℝ} (ht : (1 : ℝ) ≤ |1 - t|) : φ t = 0 := by
  have hpos : 0 < |1 - t| := lt_of_lt_of_le (by norm_num) ht
  have hfrac : (1 / |1 - t| : ℝ) ≤ 1 := (div_le_one hpos).2 ht
  have habs : |(1 / |1 - t| : ℝ)| ≤ 1 := by
    have hnonneg : 0 ≤ (1 / |1 - t| : ℝ) := by positivity
    simpa [abs_of_nonneg hnonneg] using hfrac
  have : log⁺ (1 / |1 - t|) = 0 := (Real.posLog_eq_zero_iff _).2 habs
  simpa [φ] using this

lemma φ_nonneg (t : ℝ) : 0 ≤ φ t := by
  simpa [φ] using (Real.posLog_nonneg (x := (1 / |1 - t|)))

lemma φ_le_sqrt (t : ℝ) : φ t ≤ Real.sqrt (2 / |1 - t|) := by
  simpa [φ, Real.posLog] using
    posLog_log_one_div_abs_one_sub_le_sqrt (t := t)

lemma ae_restrict_norm_phi_le_of_forall_mem {A B : ℝ} (hAB : A ≤ B) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ g t) (h : ∀ t ∈ Set.Icc A B, φ t ≤ g t) :
    (fun t : ℝ => ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A B))] fun t => ‖g t‖ := by
  refine
    MeasureTheory.ae_restrict_of_forall_mem (μ := (volume : MeasureTheory.Measure ℝ))
    (s := Set.uIoc A B)
      (by simpa using (measurableSet_uIoc : MeasurableSet (Set.uIoc A B))) ?_
  intro t ht
  have htIoc : t ∈ Set.Ioc A B := by
    simpa [Set.uIoc_of_le hAB] using ht
  have htIcc : t ∈ Set.Icc A B := ⟨le_of_lt htIoc.1, htIoc.2⟩
  have hle : φ t ≤ g t := h t htIcc
  have hφ0 : 0 ≤ φ t := φ_nonneg t
  have hg0 : 0 ≤ g t := hg t
  simpa [Real.norm_eq_abs, abs_of_nonneg hφ0, abs_of_nonneg hg0] using hle


/-!
### Bridge lemma: from the 1D singularity `φ` to a complex lower bound

On a circle `‖u‖ = r`, the quantity `log ‖1 - u/a‖` is bounded below in terms of `φ(r/‖a‖)`.
This is the local estimate in the probabilistic-radius argument.
-/

lemma log_norm_one_sub_div_ge_neg_phi {u a : ℂ} {r : ℝ}
    (hur : ‖u‖ = r) (ha : a ≠ 0) (hr : r ≠ ‖a‖) :
    Real.log ‖(1 : ℂ) - u / a‖ ≥ -φ (r / ‖a‖) := by
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnorm_eq : ‖(1 : ℂ) - u / a‖ = ‖a - u‖ / ‖a‖ := by
    have : (1 : ℂ) - u / a = (a - u) / a := by
      field_simp [ha]
    calc
      ‖(1 : ℂ) - u / a‖ = ‖(a - u) / a‖ := by simp [this]
      _ = ‖a - u‖ / ‖a‖ := by simp
  have hrev : |‖a‖ - ‖u‖| ≤ ‖a - u‖ := by
    simpa using (abs_norm_sub_norm_le a u)
  have hdiv : |‖a‖ - ‖u‖| / ‖a‖ ≤ ‖a - u‖ / ‖a‖ :=
    div_le_div_of_nonneg_right hrev (le_of_lt ha_norm)
  have habs : |1 - (r / ‖a‖)| = |‖a‖ - ‖u‖| / ‖a‖ := by
    have hu : ‖u‖ = r := hur
    have ha0 : (‖a‖ : ℝ) ≠ 0 := ha_norm.ne'
    have h1 : (1 : ℝ) - (r / ‖a‖) = (‖a‖ - r) / ‖a‖ := by
      field_simp [ha0]
    calc
      |1 - (r / ‖a‖)| = |(‖a‖ - r) / ‖a‖| := by simp [h1]
      _ = |‖a‖ - r| / ‖a‖ := by simp [abs_div, abs_of_pos ha_norm]
      _ = |‖a‖ - ‖u‖| / ‖a‖ := by simp [hu]
  have hnorm_ge : |1 - (r / ‖a‖)| ≤ ‖(1 : ℂ) - u / a‖ := by
    have : |1 - (r / ‖a‖)| ≤ ‖a - u‖ / ‖a‖ := by
      rw [habs]
      exact hdiv
    rwa [hnorm_eq]
  have hx0 : 0 < |1 - (r / ‖a‖)| := by
    have : (1 - (r / ‖a‖) : ℝ) ≠ 0 := by
      intro h0
      have : r = ‖a‖ := by
        have : r / ‖a‖ = (1 : ℝ) := by linarith
        simpa using (div_eq_iff ha_norm.ne').1 this
      exact hr this
    have : |1 - (r / ‖a‖)| ≠ 0 := by
      simpa [abs_eq_zero] using this
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm this)
  have hlogx :
      Real.log |1 - (r / ‖a‖)| ≥ -φ (r / ‖a‖) := by
    have := Real.neg_posLog_inv_le_log (x := |1 - (r / ‖a‖)|)
    simpa [φ, one_div, inv_inv, abs_sub_comm, sub_eq_add_neg] using this
  have hlog_mono :
      Real.log |1 - (r / ‖a‖)| ≤ Real.log ‖(1 : ℂ) - u / a‖ :=
    Real.log_le_log (by positivity) hnorm_ge
  linarith [hlog_mono, hlogx]

/-- The integral of the square-root majorant for `φ` on `[1/4, 4]`. -/
noncomputable def K : ℝ :=
  ∫ (t : ℝ) in (1 / 4 : ℝ)..(4 : ℝ), Real.sqrt (2 / |1 - t|) ∂volume

lemma K_nonneg : 0 ≤ K := by
  have hle : (1 / 4 : ℝ) ≤ (4 : ℝ) := by norm_num
  have hnn : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (4 : ℝ), 0 ≤ Real.sqrt (2 / |1 - t|) := by
    intro _t _ht
    exact Real.sqrt_nonneg _
  simpa [K] using (intervalIntegral.integral_nonneg
    (μ := (volume : MeasureTheory.Measure ℝ)) hle hnn)

/-- A convenient explicit constant controlling dyadic averages of `φ`. -/
noncomputable def Cφ : ℝ :=
  Real.log 2 + 4 * K + 1

lemma Cφ_pos : 0 < Cφ := by
  have hlog : 0 < Real.log 2 := by
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hK : 0 ≤ K := K_nonneg
  have : 0 < Real.log 2 + 4 * K := by nlinarith
  have : 0 < Real.log 2 + 4 * K + 1 := by linarith
  simpa [Cφ] using this

lemma intervalIntegrable_sqrt_two_div_abs_one_sub_Icc :
    IntervalIntegrable
      (fun t : ℝ => Real.sqrt (2 / |1 - t|))
      volume (1 / 4 : ℝ) (4 : ℝ) := by
  let f : ℝ → ℝ := fun u => Real.sqrt (2 / |u|)
  have hf0 : IntervalIntegrable f volume (0 : ℝ) (3 : ℝ) := by
    have hpow :
        IntervalIntegrable (fun u : ℝ => u ^ (- (2⁻¹ : ℝ))) volume (0 : ℝ) (3 : ℝ) := by
      simpa using
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (3 : ℝ))
          (r := (- (2⁻¹ : ℝ))) (by linarith : (-1 : ℝ) < - (2⁻¹ : ℝ)))
    have hpow2 :
        IntervalIntegrable (fun u : ℝ => Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) volume (0 : ℝ) (3 : ℝ) :=
      hpow.const_mul (Real.sqrt 2)
    have hEq :
        Set.EqOn f (fun u : ℝ => Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (Set.uIoc (0 : ℝ) (3 : ℝ)) := by
      intro u hu
      have hu' : u ∈ Set.Ioc (0 : ℝ) (3 : ℝ) := by
        simpa [Set.uIoc_of_le (show (0 : ℝ) ≤ 3 by norm_num)] using hu
      have hu0 : 0 < u := hu'.1
      have hu0' : 0 ≤ u := le_of_lt hu0
      have habs : |u| = u := abs_of_nonneg hu0'
      have : f u = Real.sqrt (2 / u) := by simp [f, habs]
      calc
        f u = Real.sqrt (2 / u) := this
        _ = Real.sqrt 2 / Real.sqrt u := by simp
        _ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by simp [div_eq_mul_inv]
        _ = Real.sqrt 2 * (u ^ (2⁻¹ : ℝ))⁻¹ := by simp [Real.sqrt_eq_rpow]
        _ = Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ)) := by
              have h : (u ^ (2⁻¹ : ℝ))⁻¹ = u ^ (- (2⁻¹ : ℝ)) := by
                simpa using (Real.rpow_neg hu0' (2⁻¹ : ℝ)).symm
              simp [h]
    exact
      (IntervalIntegrable.congr (a := (0 : ℝ)) (b := (3 : ℝ))
          (μ := (volume : MeasureTheory.Measure ℝ))
          (f := fun u : ℝ => Real.sqrt 2 * u ^ (- (2⁻¹ : ℝ))) (g := f) hEq.symm)
        hpow2
  have hf0' : IntervalIntegrable f volume (0 : ℝ) (3 / 4 : ℝ) :=
    hf0.mono_set (by
      intro u hu
      have hsub : Set.uIcc (0 : ℝ) (3 / 4 : ℝ) ⊆ Set.uIcc (0 : ℝ) (3 : ℝ) := by
        refine Set.uIcc_subset_uIcc ?_ ?_
        · simp
        · have h0 : (0 : ℝ) ≤ (3 / 4 : ℝ) := by nlinarith
          have h1 : (3 / 4 : ℝ) ≤ (3 : ℝ) := by nlinarith
          exact (Set.mem_uIcc).2 (Or.inl ⟨h0, h1⟩)
      exact hsub hu)
  have hleft :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume (1 / 4 : ℝ) (1 : ℝ) := by
    have htmp :
        IntervalIntegrable (fun t : ℝ => f (1 - t)) volume (1 : ℝ) ((1 : ℝ) - (3 / 4 : ℝ)) := by
      simpa using (hf0'.comp_sub_left (c := (1 : ℝ)))
    have htmp' :
        IntervalIntegrable (fun t : ℝ => f (1 - t)) volume ((1 : ℝ) - (3 / 4 : ℝ)) (1 : ℝ) :=
      htmp.symm
    have hsub : ((1 : ℝ) - (3 / 4 : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have htmp'' : IntervalIntegrable (fun t : ℝ => f (1 - t)) volume (1 / 4 : ℝ) (1 : ℝ) := by
      simpa [hsub] using htmp'
    simpa [f] using htmp''
  have hright :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume (1 : ℝ) (4 : ℝ) := by
    have htmp :
        IntervalIntegrable (fun t : ℝ => f (t - 1)) volume (1 : ℝ) ((3 : ℝ) + (1 : ℝ)) := by
      simpa using (hf0.comp_sub_right (c := (1 : ℝ)))
    have hsub : ((3 : ℝ) + (1 : ℝ)) = (4 : ℝ) := by norm_num
    have htmp' : IntervalIntegrable (fun t : ℝ => f (t - 1)) volume (1 : ℝ) (4 : ℝ) := by
      simpa [hsub] using htmp
    have hcongr :
        Set.EqOn (fun t : ℝ => f (t - 1)) (fun t : ℝ => Real.sqrt (2 / |1 - t|))
          (Set.uIoc (1 : ℝ) (4 : ℝ)) := by
      intro t _ht
      simp [f, abs_sub_comm]
    exact
      (IntervalIntegrable.congr (a := (1 : ℝ)) (b := (4 : ℝ))
          (μ := (volume : MeasureTheory.Measure ℝ))
          (f := fun t : ℝ => f (t - 1)) (g := fun t : ℝ => Real.sqrt (2 / |1 - t|)) hcongr)
        htmp'
  exact hleft.trans hright

lemma phi_le_log_two_on_dyadic_of_le_quarter {A t : ℝ} (hA : A ≤ (1 / 4 : ℝ))
    (ht : t ∈ Set.Icc A (2 * A)) :
    φ t ≤ Real.log 2 := by
  have ht_le : t ≤ (1 / 2 : ℝ) := by
    exact ht.2.trans (by nlinarith [hA])
  exact phi_le_log_two_of_le_half ht_le

lemma phi_eq_zero_of_two_le {t : ℝ} (ht : (2 : ℝ) ≤ t) : φ t = 0 := by
  have hden : (1 : ℝ) ≤ |1 - t| := by
    have : (1 : ℝ) ≤ t - 1 := by linarith
    have : (1 : ℝ) ≤ |t - 1| := by
      simpa [abs_of_nonneg (by linarith : 0 ≤ t - 1)] using this
    simpa [abs_sub_comm] using this
  exact phi_eq_zero_of_one_le_abs_one_sub hden

lemma intervalIntegrable_phi_dyadic_small {A : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ (1 / 4 : ℝ)) :
    IntervalIntegrable φ volume A (2 * A) := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hconst : IntervalIntegrable (fun _ : ℝ => (Real.log 2 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ => φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (measurable_phi.aestronglyMeasurable : _)
  have hdom :
      (fun t : ℝ => ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        fun _ => ‖(Real.log 2 : ℝ)‖ := by
    refine ae_restrict_norm_phi_le_of_forall_mem (A := A) (B := 2 * A) hA_le
      (g := fun _ => (Real.log 2 : ℝ)) (hg := fun _ => ?_) ?_
    · simpa using (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    · intro t ht
      exact phi_le_log_two_on_dyadic_of_le_quarter hA ht
  exact IntervalIntegrable.mono_fun hconst hmeas hdom

lemma intervalIntegrable_phi_dyadic_large {A : ℝ} (hA : (2 : ℝ) ≤ A) :
    IntervalIntegrable φ volume A (2 * A) := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hEq : Set.EqOn (fun t : ℝ => φ t) (fun _ => (0 : ℝ)) (Set.uIoc A (2 * A)) := by
    intro t ht
    have htIoc : t ∈ Set.Ioc A (2 * A) := by
      simpa [Set.uIoc_of_le hA_le] using ht
    exact phi_eq_zero_of_two_le (le_trans hA (le_of_lt htIoc.1))
  have hz : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  exact (IntervalIntegrable.congr (a := A) (b := (2 * A))
    (μ := (volume : MeasureTheory.Measure ℝ))
    (f := fun _ => (0 : ℝ)) (g := fun t => φ t) (by
      intro t ht
      simpa using (hEq (x := t) ht).symm)) hz

lemma intervalIntegrable_sqrt_two_div_abs_one_sub_dyadic_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume A (2 * A) := by
  have hsqrt_big :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|))
        (volume : MeasureTheory.Measure ℝ) (1 / 4 : ℝ) (4 : ℝ) :=
    intervalIntegrable_sqrt_two_div_abs_one_sub_Icc
  refine hsqrt_big.mono_set ?_
  refine Set.uIcc_subset_uIcc ?_ ?_
  · exact (Set.mem_uIcc).2 (Or.inl ⟨hA_lower, by nlinarith [hA_upper]⟩)
  · exact (Set.mem_uIcc).2 (Or.inl ⟨by nlinarith [hA_lower], by nlinarith [hA_upper]⟩)

lemma intervalIntegrable_phi_dyadic_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    IntervalIntegrable φ volume A (2 * A) := by
  have hA_le : A ≤ 2 * A := by nlinarith [hA_lower]
  have hsqrt :
      IntervalIntegrable (fun t : ℝ => Real.sqrt (2 / |1 - t|)) volume A (2 * A) :=
    intervalIntegrable_sqrt_two_div_abs_one_sub_dyadic_middle hA_lower hA_upper
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ => φ t) (volume.restrict (Set.uIoc A (2 * A))) :=
    (measurable_phi.aestronglyMeasurable : _)
  have hdom :
      (fun t : ℝ => ‖φ t‖) ≤ᶠ[ae (volume.restrict (Set.uIoc A (2 * A)))]
        fun t => ‖Real.sqrt (2 / |1 - t|)‖ := by
    refine ae_restrict_norm_phi_le_of_forall_mem (A := A) (B := 2 * A) hA_le
      (g := fun t => Real.sqrt (2 / |1 - t|)) (hg := fun _ => Real.sqrt_nonneg _) ?_
    intro t _ht
    exact φ_le_sqrt t
  exact IntervalIntegrable.mono_fun hsqrt hmeas hdom

lemma intervalIntegrable_phi_dyadic {A : ℝ} (hA : 0 ≤ A) :
    IntervalIntegrable φ volume A (2 * A) := by
  by_cases hA0 : A = 0
  · subst hA0
    simp
  cases le_total A (1 / 4 : ℝ) with
  | inl hsmall =>
      exact intervalIntegrable_phi_dyadic_small hA hsmall
  | inr hge_quarter =>
      cases le_total (2 : ℝ) A with
      | inl hbig =>
          exact intervalIntegrable_phi_dyadic_large hbig
      | inr hA_le_two =>
          exact intervalIntegrable_phi_dyadic_middle hge_quarter hA_le_two

lemma intervalIntegrable_phi_div {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    IntervalIntegrable (fun r : ℝ => φ (r / a)) volume R (2 * R) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hRa_nonneg : 0 ≤ R / a := by
    exact div_nonneg hR (le_of_lt ha)
  have hφ : IntervalIntegrable φ volume (R / a) (2 * (R / a)) :=
    intervalIntegrable_phi_dyadic (A := (R / a)) hRa_nonneg
  have := (hφ.comp_mul_right (c := (a⁻¹ : ℝ)))
  have hupper : a * (R * (a⁻¹ * 2)) = (2 * R) := by
    field_simp [ha0]
  simpa [div_eq_mul_inv, ha0, hupper, mul_assoc, mul_left_comm, mul_comm] using this

lemma log_two_le_Cφ : Real.log 2 ≤ Cφ := by
  dsimp [Cφ]
  have hK : 0 ≤ K := K_nonneg
  linarith [hK]

lemma four_mul_K_add_one_le_Cφ : (4 * K + 1 : ℝ) ≤ Cφ := by
  dsimp [Cφ]
  have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith [hlog_nonneg]

lemma integral_phi_le_Cφ_mul_small {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ (1 / 4 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hφ_int : IntervalIntegrable φ volume A (2 * A) :=
    intervalIntegrable_phi_dyadic_small hA0 hA
  have hconst : IntervalIntegrable (fun _ : ℝ => (Real.log 2 : ℝ)) volume A (2 * A) :=
    intervalIntegrable_const
  have hle_int :
      (∫ (t : ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t : ℝ) in A..(2 * A), (Real.log 2 : ℝ) ∂volume := by
    refine intervalIntegral.integral_mono_on (μ := (volume : MeasureTheory.Measure ℝ))
      hA_le hφ_int hconst ?_
    intro t ht
    exact phi_le_log_two_on_dyadic_of_le_quarter hA ht
  have hRHS :
      (∫ (t : ℝ) in A..(2 * A), (Real.log 2 : ℝ) ∂volume) = A * Real.log 2 := by
    simp [intervalIntegral.integral_const, sub_eq_add_neg, add_assoc, two_mul]
  have hcoef : A * Real.log 2 ≤ Cφ * A := by
    have := mul_le_mul_of_nonneg_left log_two_le_Cφ hA0
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  exact le_trans (by simpa [hRHS] using hle_int) hcoef

lemma integral_phi_le_Cφ_mul_large {A : ℝ} (hA : (2 : ℝ) ≤ A) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  have hA_le : A ≤ 2 * A := by nlinarith
  have hφ0 : Set.EqOn (fun t : ℝ => φ t) (fun _ => (0 : ℝ)) (Set.uIcc A (2 * A)) := by
    intro t ht
    have ht' : t ∈ Set.Icc A (2 * A) := by
      simpa [Set.uIcc_of_le hA_le] using ht
    exact phi_eq_zero_of_two_le (le_trans hA ht'.1)
  have hzero : (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) = 0 := by
    simpa using intervalIntegral.integral_congr (μ := (volume : MeasureTheory.Measure ℝ)) hφ0
  have hnonneg : (0 : ℝ) ≤ Cφ * A := mul_nonneg (le_of_lt Cφ_pos) (by linarith)
  simpa [hzero] using hnonneg

lemma integral_sqrt_two_div_abs_one_sub_le_K_dyadic_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), Real.sqrt (2 / |1 - t|) ∂volume) ≤ K := by
  let s (t : ℝ) : ℝ := Real.sqrt (2 / |1 - t|)
  have hA_le : A ≤ 2 * A := by nlinarith [hA_lower]
  have hA_upper' : (2 * A : ℝ) ≤ 4 := by nlinarith [hA_upper]
  have hsqrt_big : IntervalIntegrable s volume (1 / 4 : ℝ) (4 : ℝ) := by
    simpa [s] using intervalIntegrable_sqrt_two_div_abs_one_sub_Icc
  have hle_K :
      (∫ (t : ℝ) in A..(2 * A), s t ∂volume)
        ≤ ∫ (t : ℝ) in (1 / 4 : ℝ)..(4 : ℝ), s t ∂volume := by
    refine intervalIntegral.integral_mono_interval (μ := (volume : MeasureTheory.Measure ℝ))
      (c := (1 / 4 : ℝ)) (d := (4 : ℝ)) (a := A) (b := (2 * A))
      hA_lower hA_le hA_upper' ?_ hsqrt_big
    exact Filter.Eventually.of_forall (fun _t => Real.sqrt_nonneg _)
  simpa [K, s] using hle_K

lemma K_le_four_mul_K_add_one_mul_of_quarter_le {A : ℝ} (hA : (1 / 4 : ℝ) ≤ A) :
    K ≤ (4 * K + 1) * A := by
  have hcoef : 1 ≤ 4 * A := by nlinarith [hA]
  have hK : 0 ≤ K := K_nonneg
  nlinarith [hK, hcoef]

lemma integral_phi_le_Cφ_mul_middle {A : ℝ}
    (hA_lower : (1 / 4 : ℝ) ≤ A) (hA_upper : A ≤ (2 : ℝ)) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  let s (t : ℝ) : ℝ := Real.sqrt (2 / |1 - t|)
  have hA_le : A ≤ 2 * A := by nlinarith [hA_lower]
  have hφ_int : IntervalIntegrable φ volume A (2 * A) :=
    intervalIntegrable_phi_dyadic_middle hA_lower hA_upper
  have hsqrt : IntervalIntegrable s volume A (2 * A) := by
    simpa [s] using
      intervalIntegrable_sqrt_two_div_abs_one_sub_dyadic_middle hA_lower hA_upper
  have hle_int :
      (∫ (t : ℝ) in A..(2 * A), φ t ∂volume)
        ≤ ∫ (t : ℝ) in A..(2 * A), s t ∂volume := by
    refine intervalIntegral.integral_mono_on
      (μ := (volume : MeasureTheory.Measure ℝ)) hA_le hφ_int hsqrt ?_
    intro t _ht
    exact φ_le_sqrt t
  have hsqrt_le : (∫ (t : ℝ) in A..(2 * A), s t ∂volume) ≤ (4 * K + 1) * A := by
    have hK : (∫ (t : ℝ) in A..(2 * A), s t ∂volume) ≤ K := by
      simpa [s] using integral_sqrt_two_div_abs_one_sub_le_K_dyadic_middle hA_lower hA_upper
    exact le_trans hK (K_le_four_mul_K_add_one_mul_of_quarter_le hA_lower)
  have hcoef : (4 * K + 1 : ℝ) * A ≤ Cφ * A :=
    mul_le_mul_of_nonneg_right four_mul_K_add_one_le_Cφ (by nlinarith [hA_lower])
  exact le_trans hle_int (le_trans hsqrt_le hcoef)

lemma integral_phi_le_Cφ_mul {A : ℝ} (hA : 0 ≤ A) :
    (∫ (t : ℝ) in A..(2 * A), φ t ∂volume) ≤ Cφ * A := by
  by_cases hA0 : A = 0
  · subst hA0
    simp [Cφ, φ, K]
  cases le_total A (1 / 4 : ℝ) with
  | inl hsmall =>
      exact integral_phi_le_Cφ_mul_small hA hsmall
  | inr hge_quarter =>
      cases le_total (2 : ℝ) A with
      | inl hbig =>
          exact integral_phi_le_Cφ_mul_large hbig
      | inr hA_le_two =>
          exact integral_phi_le_Cφ_mul_middle hge_quarter hA_le_two

/-!
### A “good radius” lemma (probabilistic-radius / Cartan averaging)

This is the abstract selection principle used in the dyadic averaging: if an averaged singularity
kernel has controlled integral on `[R,2R]`, then there exists a radius `r ∈ (R,2R]` where the
pointwise sum is controlled.
-/

open scoped BigOperators

lemma volume_Ioc_two_mul_ne_zero {R : ℝ} (hR : 0 < R) :
    (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)) ≠ 0 := by
  have hpos : (0 : ℝ) < 2 * R - R := by nlinarith [hR]
  simp [Real.volume_Ioc, ENNReal.ofReal_eq_zero, not_le_of_gt hpos]

lemma volume_Ioc_two_mul_diff_finset_ne_zero (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
  have hbad_meas : (volume : MeasureTheory.Measure ℝ) (bad : Set ℝ) = 0 := by
    simpa using (bad.measure_zero (μ := (volume : MeasureTheory.Measure ℝ)))
  have hdiff :
      (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R) \ (bad : Set ℝ))
        = (volume : MeasureTheory.Measure ℝ) (Set.Ioc R (2 * R)) := by
    simpa [Set.sdiff_eq, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (MeasureTheory.measure_sdiff_null (s := Set.Ioc R (2 * R)) (t := (bad : Set ℝ))
        hbad_meas)
  simpa [hdiff] using volume_Ioc_two_mul_ne_zero hR

lemma restrict_volume_Ioc_two_mul_diff_finset_ne_zero (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
  have hsubset : Set.Ioc R (2 * R) \ (bad : Set ℝ) ⊆ Set.Ioc R (2 * R) := by
    intro r hr
    exact hr.1
  have hinter :
      (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ∩ Set.Ioc R (2 * R)
        = (Set.Ioc R (2 * R) \ (bad : Set ℝ)) := by
    exact Set.inter_eq_left.mpr hsubset
  simpa [MeasureTheory.Measure.restrict_apply, measurableSet_Ioc, hinter] using
    volume_Ioc_two_mul_diff_finset_ne_zero bad hR

lemma integral_phi_div_le_Cφ_mul {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (∫ (r : ℝ) in R..(2 * R), φ (r / a) ∂volume) ≤ Cφ * R := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hrew :
      (∫ (r : ℝ) in R..(2 * R), φ (r / a) ∂volume)
        = a * (∫ (t : ℝ) in (R / a)..(2 * R / a), φ t ∂volume) := by
    simp [smul_eq_mul, mul_left_comm, mul_comm, div_eq_mul_inv, ha0]
  rw [hrew]
  have hA : 0 ≤ R / a := by
    exact div_nonneg hR ha.le
  have hle : (∫ (t : ℝ) in (R / a)..(2 * (R / a)), φ t ∂volume) ≤ Cφ * (R / a) :=
    integral_phi_le_Cφ_mul (A := R / a) hA
  have hEq : (2 * R / a) = 2 * (R / a) := by ring
  have hle' :
      (∫ (t : ℝ) in (R / a)..(2 * R / a), φ t ∂volume) ≤ Cφ * (R / a) := by
    simpa [hEq] using hle
  have ha_nonneg : 0 ≤ a := ha.le
  have := mul_le_mul_of_nonneg_left hle' ha_nonneg
  have hRHS : a * (Cφ * (R / a)) = Cφ * R := by
    field_simp [ha0]
  simpa [hRHS, mul_assoc, mul_left_comm, mul_comm] using this

lemma intervalIntegrable_sum_mul_phi_div
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (∑ i ∈ s, fun r : ℝ => w i * φ (r / a i))
      volume R (2 * R) := by
  refine IntervalIntegrable.sum (μ := volume) (a := R) (b := 2 * R)
    (s := s) (f := fun i : ι => fun r : ℝ => w i * φ (r / a i)) ?_
  intro i hi
  have hφi : IntervalIntegrable (fun r : ℝ => φ (r / a i)) volume R (2 * R) :=
    intervalIntegrable_phi_div (a := a i) (R := R) (ha i hi) hR
  simpa [mul_assoc] using hφi.const_mul (w i)

lemma integral_sum_mul_phi_div_le_Cφ_mul_sum
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in R..(2 * R), (∑ i ∈ s, fun r : ℝ => w i * φ (r / a i)) r ∂volume)
      ≤ Cφ * (∑ i ∈ s, w i) * R := by
  have hint : ∀ i ∈ s, IntervalIntegrable (fun r : ℝ => w i * φ (r / a i))
      volume R (2 * R) := by
    intro i hi
    have hφi : IntervalIntegrable (fun r : ℝ => φ (r / a i)) volume R (2 * R) :=
      intervalIntegrable_phi_div (a := a i) (R := R) (ha i hi) hR
    simpa [mul_assoc] using hφi.const_mul (w i)
  have hsum_int :
      (∫ r in R..(2 * R), (∑ i ∈ s, fun r : ℝ => w i * φ (r / a i)) r ∂volume)
        = ∑ i ∈ s, ∫ r in R..(2 * R), (fun r : ℝ => w i * φ (r / a i)) r
            ∂volume := by
    simpa using
      (intervalIntegral.integral_finsetSum (μ := volume) (a := R) (b := 2 * R)
        (s := s) (f := fun i : ι => fun r : ℝ => w i * φ (r / a i)) hint)
  rw [hsum_int]
  have hsum_le :
      (∑ i ∈ s, ∫ r in R..(2 * R), (fun r : ℝ => w i * φ (r / a i)) r ∂volume)
        ≤ ∑ i ∈ s, w i * (Cφ * R) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hphi :
        (∫ r in R..(2 * R), φ (r / a i) ∂volume) ≤ Cφ * R :=
      integral_phi_div_le_Cφ_mul (a := a i) (R := R) (ha i hi) hR
    have := mul_le_mul_of_nonneg_left hphi (hw i hi)
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  refine le_trans hsum_le ?_
  have : (∑ i ∈ s, w i * (Cφ * R)) = Cφ * (∑ i ∈ s, w i) * R := by
    calc
      (∑ i ∈ s, w i * (Cφ * R)) = (∑ i ∈ s, w i) * (Cφ * R) := by
        simp [Finset.sum_mul]
      _ = Cφ * (∑ i ∈ s, w i) * R := by
        ac_rfl
  exact le_of_eq this

lemma exists_radius_Ioc_sum_mul_phi_div_le_Cφ_mul_sum_avoid
    {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i)
    (bad : Finset ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Set.Ioc R (2 * R), r ∉ bad ∧
      (∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i) := by
  by_contra hbad
  have hforall :
      ∀ r ∈ Set.Ioc R (2 * R), r ∉ bad →
        Cφ * (∑ i ∈ s, w i) < (∑ i ∈ s, w i * φ (r / a i)) := by
    intro r hr hrbad
    have : ¬(∑ i ∈ s, w i * φ (r / a i)) ≤ Cφ * (∑ i ∈ s, w i) := by
      intro hle
      exact hbad ⟨r, hr, hrbad, hle⟩
    exact lt_of_not_ge this
  let g : ℝ → ℝ := ∑ i ∈ s, fun r : ℝ => w i * φ (r / a i)
  have hg_int : IntervalIntegrable g volume R (2 * R) := by
    simpa [g] using intervalIntegrable_sum_mul_phi_div s w a ha hR.le
  have hconst_int :
      IntervalIntegrable (fun _r : ℝ => Cφ * (∑ i ∈ s, w i)) volume R (2 * R) :=
    intervalIntegrable_const
  have hlt_meas :
      (volume.restrict (Set.Ioc R (2 * R)))
        {r | Cφ * (∑ i ∈ s, w i) < g r} ≠ 0 := by
    have hall : Set.Ioc R (2 * R) \ (bad : Set ℝ) ⊆ {r | Cφ * (∑ i ∈ s, w i) < g r} := by
      intro r hr
      have hrIoc : r ∈ Set.Ioc R (2 * R) := hr.1
      have hrbad : r ∉ bad := by simpa using hr.2
      simpa [g] using hforall r hrIoc hrbad
    have hle :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ))
          ≤ (volume.restrict (Set.Ioc R (2 * R))) {r | Cφ * (∑ i ∈ s, w i) < g r} :=
      MeasureTheory.measure_mono hall
    have hpos' :
        (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) ≠ 0 := by
      exact restrict_volume_Ioc_two_mul_diff_finset_ne_zero bad hR
    intro hzero
    have : (volume.restrict (Set.Ioc R (2 * R))) (Set.Ioc R (2 * R) \ (bad : Set ℝ)) = 0 :=
      le_antisymm (le_trans hle (le_of_eq hzero)) (by positivity)
    exact hpos' this
  have hlt_int :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume)
        < ∫ r in R..(2 * R), g r ∂volume := by
    have hab : R ≤ 2 * R := by nlinarith [hR.le]
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero (μ := volume)
      (a := R) (b := 2 * R) (f := fun _ => (Cφ * (∑ i ∈ s, w i))) (g := g)
      hab hconst_int hg_int ?_ hlt_meas
    have hmem : ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∈ Set.Ioc R (2 * R) :=
      MeasureTheory.ae_restrict_mem (by simp)
    have hnotBad :
        ∀ᵐ r ∂ (volume.restrict (Set.Ioc R (2 * R))), r ∉ (bad : Set ℝ) := by
      simpa using
        (bad.finite_toSet.countable.ae_notMem (μ := (volume.restrict (Set.Ioc R (2 * R)))))
    filter_upwards [hmem, hnotBad] with r hrIoc hrNotBad
    have hrNotBad' : r ∉ bad := by simpa using hrNotBad
    exact le_of_lt (by simpa [g] using hforall r hrIoc hrNotBad')
  have hconst_eval :
      (∫ r in R..(2 * R), (Cφ * (∑ i ∈ s, w i)) ∂volume) = Cφ * (∑ i ∈ s, w i) * R := by
    simp [intervalIntegral.integral_const, sub_eq_add_neg, mul_comm]
    ring
  have hg_le :
      (∫ r in R..(2 * R), g r ∂volume) ≤ Cφ * (∑ i ∈ s, w i) * R := by
    simpa [g] using integral_sum_mul_phi_div_le_Cφ_mul_sum s w a hw ha hR.le
  have : ¬(Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R) := lt_irrefl _
  have hcontra : Cφ * (∑ i ∈ s, w i) * R < Cφ * (∑ i ∈ s, w i) * R := by
    have := hlt_int
    simpa [hconst_eval] using (this.trans_le hg_le)
  exact this hcontra


end CartanBound
end Complex

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
## Pointwise inverse bounds for Weierstrass factors in Cartan-type arguments

This file bundles two pointwise estimates used in Cartan/minimum-modulus arguments for Hadamard
factorization:

- a bound in the “near regime”, combining `Complex.CartanBound.log_norm_one_sub_div_ge_neg_phi` with
  the general lower bound `Complex.log_norm_weierstrassFactor_ge_log_norm_one_sub_sub`;
- a bound in the “far regime” (`‖u / a‖ ≤ 1 / 2`), based on
  `Complex.log_norm_weierstrassFactor_ge_neg_two_pow`.

The results are stated in a form convenient for divisor-indexed zero enumerations.
-/

@[expose] section

noncomputable section

namespace Complex.Hadamard

open Complex Real

/-!
### Auxiliary: bound `max 1 (‖u/a‖^m)` by `1 + (r/‖a‖)^τ`

This is the small “exponent comparison” lemma that occurs everywhere in the near regime.
-/

lemma max_one_norm_div_pow_le_one_add_rpow
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r)
    (hmτ : (m : ℝ) ≤ τ) :
    max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ := by
  by_cases hx : ‖u / a‖ ≤ 1
  · have hpowm_le1 : ‖u / a‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg (u / a)) hx
    have hr0 : 0 ≤ r := by simpa [hur] using (norm_nonneg u)
    have hbase : 0 ≤ r / ‖a‖ := div_nonneg hr0 (norm_nonneg a)
    have hnonneg : 0 ≤ (r / ‖a‖) ^ τ := Real.rpow_nonneg hbase τ
    have hle1 : (1 : ℝ) ≤ 1 + (r / ‖a‖) ^ τ := le_add_of_nonneg_right hnonneg
    have hle2 : ‖u / a‖ ^ m ≤ 1 + (r / ‖a‖) ^ τ := hpowm_le1.trans hle1
    exact (max_le_iff).2 ⟨hle1, hle2⟩
  · have hx1 : 1 < ‖u / a‖ := lt_of_not_ge hx
    have hpow :
        (‖u / a‖ : ℝ) ^ (m : ℝ) ≤ (‖u / a‖ : ℝ) ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1) hmτ
    have hpow' : ‖u / a‖ ^ m ≤ (‖u / a‖ : ℝ) ^ τ := by
      simpa [Real.rpow_natCast] using hpow
    have hmax_add : max 1 (‖u / a‖ ^ m) ≤ 1 + ‖u / a‖ ^ m := by
      refine max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have : max 1 (‖u / a‖ ^ m) ≤ 1 + (‖u / a‖ : ℝ) ^ τ :=
      hmax_add.trans (by nlinarith [hpow'])
    simpa [norm_div, hur] using this

/-!
### Near regime: `‖(E_m(u/a))⁻¹‖` controlled by `φ(r/‖a‖)` plus an exponent term.
-/

lemma norm_inv_weierstrassFactor_le_exp_near
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r) (ha : a ≠ 0) (hr : r ≠ ‖a‖)
    (hmτ : (m : ℝ) ≤ τ) :
    ‖(weierstrassFactor m (u / a))⁻¹‖
      ≤ Real.exp (CartanBound.φ (r / ‖a‖) + (m : ℝ) * (1 + (r / ‖a‖) ^ τ)) := by
  have hlog_one :
      Real.log ‖(1 : ℂ) - u / a‖ ≥ -CartanBound.φ (r / ‖a‖) :=
    CartanBound.log_norm_one_sub_div_ge_neg_phi (hur := hur) (ha := ha) (hr := hr)
  have hbase :=
    log_norm_weierstrassFactor_ge_log_norm_one_sub_sub (m := m) (z := (u / a))
  have hlogE :
      Real.log ‖weierstrassFactor m (u / a)‖
        ≥ -CartanBound.φ (r / ‖a‖) - (m : ℝ) * max 1 (‖u / a‖ ^ m) := by
    have hpls :=
      norm_partialLogSum_le_nat_mul_max_one_norm_pow m (u / a)
    linarith [hbase, hlog_one, hpls]
  have hmax :
      max 1 (‖u / a‖ ^ m) ≤ 1 + (r / ‖a‖) ^ τ :=
    max_one_norm_div_pow_le_one_add_rpow (m := m) (τ := τ) (r := r) (u := u) (a := a) hur hmτ
  have hneglog :
      -Real.log ‖weierstrassFactor m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m : ℝ) * (1 + (r / ‖a‖) ^ τ) := by
    have : -Real.log ‖weierstrassFactor m (u / a)‖
        ≤ CartanBound.φ (r / ‖a‖) + (m : ℝ) * max 1 (‖u / a‖ ^ m) := by
      linarith [hlogE]
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    exact this.trans (by nlinarith [mul_le_mul_of_nonneg_left hmax hm0])
  have hpos : 0 < ‖weierstrassFactor m (u / a)‖ := by
    have : weierstrassFactor m (u / a) ≠ 0 := by
      intro h0
      have : u / a = (1 : ℂ) := (weierstrassFactor_eq_zero_iff m (u / a)).1 h0
      have : u = a := (div_eq_one_iff_eq ha).1 this
      have : r = ‖a‖ := by simpa [this] using hur.symm
      exact (hr this).elim
    exact norm_pos_iff.2 this
  have hEq :
      ‖(weierstrassFactor m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖weierstrassFactor m (u / a)‖) := by
    simp [norm_inv, Real.exp_neg, Real.exp_log hpos]
  have := Real.exp_le_exp.2 hneglog
  simpa [hEq] using this

/-!
### Far regime: if `‖u/a‖ ≤ 1/2` then `‖(E_m(u/a))⁻¹‖ ≤ exp(2*(r/‖a‖)^τ)`
-/

lemma norm_inv_weierstrassFactor_le_exp_far
    {m : ℕ} {τ r : ℝ} {u a : ℂ}
    (hur : ‖u‖ = r) (ha : a ≠ 0)
    (hz : ‖u / a‖ ≤ (1 / 2 : ℝ)) (hτ_le : τ ≤ (m + 1 : ℝ)) :
    ‖(weierstrassFactor m (u / a))⁻¹‖ ≤ Real.exp ((2 : ℝ) * (r / ‖a‖) ^ τ) := by
  by_cases hu : u = 0
  · subst hu
    have hr0 : r = 0 := by simpa [hur] using (norm_zero : ‖(0 : ℂ)‖ = 0)
    subst hr0
    have h0 : 0 ≤ ((0 : ℝ) / ‖a‖) ^ τ := by
      exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 0 / ‖a‖) τ
    have h0' : 0 ≤ (2 : ℝ) * ((0 : ℝ) / ‖a‖) ^ τ := mul_nonneg (by norm_num) h0
    have hexp : (1 : ℝ) ≤ Real.exp ((2 : ℝ) * ((0 : ℝ) / ‖a‖) ^ τ) :=
      (Real.one_le_exp_iff).2 h0'
    simpa using hexp
  have hlogE :=
    log_norm_weierstrassFactor_ge_neg_two_pow (m := m) (z := (u / a)) hz
  have hneglog : -Real.log ‖weierstrassFactor m (u / a)‖ ≤ (2 : ℝ) * (r / ‖a‖) ^ τ := by
    have h1 : -Real.log ‖weierstrassFactor m (u / a)‖ ≤ (2 : ℝ) * ‖u / a‖ ^ (m + 1) := by
      linarith [hlogE]
    set x : ℝ := ‖u / a‖
    have hx1 : x ≤ 1 := le_trans (by simpa [x] using hz) (by norm_num)
    have hxpos : 0 < x := by
      simpa [x] using (norm_pos_iff.2 (div_ne_zero hu ha))
    have hτ_le' : τ ≤ ((m + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hτ_le
    have hpow_rpow : x ^ ((m + 1 : ℕ) : ℝ) ≤ x ^ τ :=
      Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hτ_le'
    have hpow : x ^ (m + 1) ≤ x ^ τ := by
      simpa [← Real.rpow_natCast] using hpow_rpow
    have h2x : (2 : ℝ) * x ^ (m + 1) ≤ (2 : ℝ) * x ^ τ :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : (2 : ℝ) * ‖u / a‖ ^ (m + 1) ≤ (2 : ℝ) * (‖u / a‖ : ℝ) ^ τ := by
      simpa [x] using h2x
    have h3 : (‖u‖ / ‖a‖) ^ τ = (r / ‖a‖) ^ τ := by
      simp [hur]
    exact (h1.trans h2).trans_eq (by simp [h3])
  have hpos : 0 < ‖weierstrassFactor m (u / a)‖ := by
    have : weierstrassFactor m (u / a) ≠ 0 := by
      intro h0
      have : u / a = (1 : ℂ) := (weierstrassFactor_eq_zero_iff m (u / a)).1 h0
      have : u = a := (div_eq_one_iff_eq ha).1 this
      have : (‖u / a‖ : ℝ) = 1 := by simpa [this] using (by simp [ha])
      linarith [hz, this]
    exact norm_pos_iff.2 this
  have hEq :
      ‖(weierstrassFactor m (u / a))⁻¹‖ =
        Real.exp (-Real.log ‖weierstrassFactor m (u / a)‖) := by
    simp [norm_inv, Real.exp_neg, Real.exp_log hpos]
  have := Real.exp_le_exp.2 hneglog
  simpa [hEq] using this

end Complex.Hadamard

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
## Cartan bookkeeping: bound finite sums of the majorant

This file isolates the finite-sum estimate used in the Cartan/minimum-modulus argument:
we bound finite partial sums `∑_{p∈s} b p` of the majorant exponent `b` by
`Cprod * (1+r)^τ`, where `Cprod` depends only on `τ`, `m`, and the τ-sum `Sτ`.
-/

@[expose] section

noncomputable section

namespace Complex.Hadamard

open scoped BigOperators
open Filter Finset Real Topology

section CartanFiniteSum

variable {α : Type*}

/-- A function supported on a finite set is summable. -/
private lemma summable_ite_mem_finset [DecidableEq α] (s : Finset α) (u : α → ℝ) :
    Summable (fun a => if a ∈ s then u a else 0) :=
  summable_of_ne_finset_zero (s := s) fun a ha => by simp [ite_eq_right ha]

/-- The tsum of a finset-supported function is the finset sum. -/
private lemma tsum_ite_mem_finset [DecidableEq α] (s : Finset α) (u : α → ℝ) :
    (∑' a, if a ∈ s then u a else 0) = ∑ a ∈ s, u a := by
  classical
  simpa [Finset.sum_ite] using
    (hasSum_sum_of_ne_finset_zero (s := s) (f := fun a => if a ∈ s then u a else 0)
      fun a ha => by simp [ite_eq_right ha]).tsum_eq

/-- Split a tsum of four summable summands. -/
private lemma tsum_add_four (u₁ u₂ u₃ u₄ : α → ℝ)
    (h₁ : Summable u₁) (h₂ : Summable u₂) (h₃ : Summable u₃) (h₄ : Summable u₄) :
    tsum (fun a => ((u₁ a + u₂ a) + u₃ a) + u₄ a)
      = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
  calc
    tsum (fun a => ((u₁ a + u₂ a) + u₃ a) + u₄ a)
        = tsum (fun a => (u₁ a + u₂ a) + (u₃ a + u₄ a)) := by
          simp [add_comm, add_left_comm]
    _ = tsum (fun a => u₁ a + u₂ a) + tsum (fun a => u₃ a + u₄ a) :=
        Summable.tsum_add (h₁.add h₂) (h₃.add h₄)
    _ = tsum u₁ + tsum u₂ + tsum u₃ + tsum u₄ := by
        rw [Summable.tsum_add h₁ h₂, Summable.tsum_add h₃ h₄]
        ring

end CartanFiniteSum

/-- The Cartan product constant used in the Hadamard minimum-modulus bounds. -/
noncomputable def cartanProductConstant (m : ℕ) (τ Sτ : ℝ) : ℝ :=
  ((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 3) * (Sτ + 1)

lemma cartanProductConstant_nonneg {m : ℕ} {τ Sτ : ℝ} (hSτ : 0 ≤ Sτ) :
    0 ≤ cartanProductConstant m τ Sτ := by
  have hS : 0 ≤ Sτ + 1 := by linarith
  have hA : 0 ≤ (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 3 := by
    have hCφ : 0 ≤ CartanBound.Cφ := le_of_lt CartanBound.Cφ_pos
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have h4τ : 0 ≤ (4 : ℝ) ^ τ := by positivity
    nlinarith [hCφ, hm0, h4τ]
  simpa [cartanProductConstant] using mul_nonneg hA hS

lemma rpow_div_norm_divisorZeroIndex₀_eq
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    (r / ‖divisorZeroIndex₀_val p‖) ^ τ =
      (r ^ τ) * ((‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ) := by
  have hp : 0 ≤ (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) := by positivity
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (Real.mul_rpow (x := r) (y := (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ)) (z := τ) hr hp)

lemma tsum_rpow_div_norm_divisorZeroIndex₀_eq
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r) :
    (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
      = (r ^ τ) * ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
  calc
    (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
        = ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
            (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ := by
            refine tsum_congr ?_
            intro p
            exact rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p
    _ = (r ^ τ) * ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
        simp [tsum_mul_left]

lemma tsum_two_mul_rpow_div_norm_divisorZeroIndex₀_le
    {f : ℂ → ℂ} {r τ : ℝ} (hr : 0 ≤ r) (hτ_nonneg : 0 ≤ τ) :
    (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (2 : ℝ) * (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
      ≤ (2 : ℝ) * ((∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have htsum :
      (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (2 : ℝ) * (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
        = (2 : ℝ) * (r ^ τ) * Sτ := by
    calc
      (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (2 : ℝ) * (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
          = (2 : ℝ) * ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
              (r / ‖divisorZeroIndex₀_val p‖) ^ τ := by
              simp [tsum_mul_left]
      _ = (2 : ℝ) * ((r ^ τ) * Sτ) := by
              rw [tsum_rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr]
      _ = (2 : ℝ) * (r ^ τ) * Sτ := by ring
  have hSτ_nonneg : 0 ≤ Sτ :=
    tsum_nonneg (fun _ => Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)
  have h1r : r ^ τ ≤ (1 + r) ^ τ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hτ_nonneg
  have hS : Sτ ≤ Sτ + 1 := by linarith
  have hle : (r ^ τ) * Sτ ≤ (1 + r) ^ τ * (Sτ + 1) :=
    mul_le_mul h1r hS (by linarith) (by positivity)
  rw [htsum]
  have : (2 : ℝ) * (r ^ τ) * Sτ ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
    nlinarith [hle]
  simpa [Sτ, mul_assoc, mul_left_comm, mul_comm] using this

lemma sum_rpow_div_norm_divisorZeroIndex₀_le
    {f : ℂ → ℂ} {r τ : ℝ} (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hr : 0 ≤ r) (hτ_nonneg : 0 ≤ τ)
    (hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    (∑ p ∈ small, (r / ‖divisorZeroIndex₀_val p‖) ^ τ)
      ≤ ((∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) + 1) * (1 + r) ^ τ := by
  set Sτ : ℝ :=
    ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have hsum_inv :
      (∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ) ≤ Sτ := by
    have hnn : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        0 ≤ (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ := by
      intro p
      positivity
    simpa [Sτ] using
      (Summable.sum_le_tsum (s := small)
        (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ)
        (fun p _ => hnn p) hsumτ)
  have hsum_eq :
      ∑ p ∈ small, (r / ‖divisorZeroIndex₀_val p‖) ^ τ =
        (r ^ τ) * ∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ := by
    simp [rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr, Finset.mul_sum]
  have h1r : r ^ τ ≤ (1 + r) ^ τ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hτ_nonneg
  have hS : (∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ) ≤ Sτ + 1 := by
    linarith [hsum_inv]
  have hle :
      (r ^ τ) * (∑ p ∈ small, (‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ)
        ≤ (1 + r) ^ τ * (Sτ + 1) :=
    mul_le_mul h1r hS (by positivity) (by positivity)
  simpa [Sτ, hsum_eq, mul_assoc, mul_left_comm, mul_comm] using hle

lemma add_four_le_add_two_mul_of_le {x₁ x₂ x₃ x₄ A B C : ℝ}
    (h₁ : x₁ ≤ A) (h₂ : x₂ ≤ B) (h₃ : x₃ ≤ B) (h₄ : x₄ ≤ C) :
    x₁ + x₂ + x₃ + x₄ ≤ A + 2 * B + C := by
  nlinarith

lemma cartan_majorant_four_term_bound
    {xφ x0 xm xt Cφ m q Y T : ℝ}
    (hφ : xφ ≤ Cφ * q * Y * T)
    (h0 : x0 ≤ m * q * Y * T)
    (hm : xm ≤ m * q * Y * T)
    (ht : xt ≤ (2 : ℝ) * Y * T) :
    xφ + x0 + xm + xt ≤ (Cφ + (2 : ℝ) * m) * q * Y * T + (2 : ℝ) * Y * T := by
  have h :=
    add_four_le_add_two_mul_of_le hφ h0 hm ht
  have hring :
      Cφ * (q * (Y * T)) + 2 * (m * (q * (Y * T))) + 2 * (Y * T)
        = (Cφ + (2 : ℝ) * m) * (q * (Y * T)) + (2 : ℝ) * (Y * T) := by
    ring
  simpa [mul_assoc, hring] using h

lemma cartan_majorant_add_two_factor (A Y T : ℝ) :
    A * Y * T + (2 : ℝ) * Y * T = ((A + 2) * Y) * T := by
  ring

lemma cartan_majorant_pad_two_to_three {A S T : ℝ} (hS : 0 ≤ S + 1) (hT : 0 ≤ T) :
    ((A + 2) * (S + 1)) * T ≤ ((A + 3) * (S + 1)) * T := by
  have h : (A + 2) * (S + 1) ≤ (A + 3) * (S + 1) := by
    nlinarith
  exact mul_le_mul_of_nonneg_right h hT

lemma cartan_majorant_nonneg
    {f : ℂ → ℂ} {m : ℕ} {τ r : ℝ} (hr : 0 ≤ r)
    (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    letI : DecidableEq (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
    let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    ∀ p, 0 ≤ b p := by
  classical
  dsimp
  intro p
  let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun q => ‖divisorZeroIndex₀_val q‖
  have hap : ap p = ‖divisorZeroIndex₀_val p‖ := rfl
  by_cases hp : p ∈ small
  · have hφ : 0 ≤ CartanBound.φ (r / ap p) := CartanBound.φ_nonneg (t := r / ap p)
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have h1 : 0 ≤ (1 + (r / ap p) ^ τ) := by positivity
    have : 0 ≤ CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ) := by
      nlinarith [hφ, hm0, h1]
    simpa [hap, hp, ap] using this
  · have hbase : 0 ≤ r / ap p := div_nonneg hr (by positivity)
    have hpow : 0 ≤ (r / ap p) ^ τ := Real.rpow_nonneg hbase τ
    have : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := mul_nonneg (by norm_num) hpow
    simpa [hap, hp, ap] using this

lemma cartan_majorant_summable
    {f : ℂ → ℂ} {m : ℕ} {τ r : ℝ} (hr : 0 ≤ r)
    (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    letI : DecidableEq (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
    let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    Summable b := by
  classical
  dsimp
  let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun q => ‖divisorZeroIndex₀_val q‖
  let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p =>
      if p ∈ small then
        CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2 : ℝ) * (r / ap p) ^ τ
  have hb : Summable b := by
    let b₁ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else 0
    let b₂ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then 0 else (2 : ℝ) * (r / ap p) ^ τ
    have hb_decomp : b = fun p => b₁ p + b₂ p := by
      funext p
      by_cases hp : p ∈ small <;> simp [b, b₁, b₂, hp]
    have hb₁ : Summable b₁ := by
      simpa [b₁] using
        summable_ite_mem_finset small
          (fun p => CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ))
    have hb₂ : Summable b₂ := by
      have hconst :
          Summable (fun p =>
            (2 : ℝ) * (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :=
        hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
      refine Summable.of_nonneg_of_le
        (fun p => by
          by_cases hp : p ∈ small
          · simp [b₂, hp]
          · have : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := by positivity
            simpa [b₂, hp] using this)
        (fun p => ?_) hconst
      by_cases hp : p ∈ small
      · have : 0 ≤ (2 : ℝ) * (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by positivity
        simpa [b₂, hp] using this
      · have hrpow : (r / ap p) ^ τ = (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
          simpa [ap] using rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p
        simp [b₂, hp, hrpow, mul_assoc, mul_left_comm, mul_comm]
    simpa [hb_decomp] using hb₁.add hb₂
  refine hb.congr ?_
  intro p
  by_cases hp : p ∈ small <;> simp [b, ap, hp]

lemma cartan_card_small_le
    {f : ℂ → ℂ} {τ R : ℝ} (hRpos : 0 < R) (hτ_nonneg : 0 ≤ τ)
    (small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hsmall : ∀ p ∈ small, ‖divisorZeroIndex₀_val p‖ ≤ 4 * R)
    (hsumτ :
      Summable
        (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    (small.card : ℝ)
      ≤ (4 * R) ^ τ
          * ((∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
                ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) + 1) := by
  classical
  set Sτ : ℝ :=
    ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have hsum_le : (∑ p ∈ small, ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) ≤ Sτ := by
    have hnn :
        ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          0 ≤ ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
      intro p
      exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
    simpa [Sτ] using
      (Summable.sum_le_tsum (s := small)
        (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)
        (fun p _ => hnn p) hsumτ)
  have hgeom_sum :
      (small.card : ℝ) ≤ ∑ p ∈ small, (4 * R) ^ τ * ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    have hcard_eq : (small.card : ℝ) = ∑ p ∈ small, (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_le : ‖divisorZeroIndex₀_val p‖ ≤ 4 * R := hsmall p hp
    have hap : 0 < ‖divisorZeroIndex₀_val p‖ :=
      norm_pos_iff.2 (divisorZeroIndex₀_val_ne_zero p)
    have hbase : (1 : ℝ) ≤ (4 * R) / ‖divisorZeroIndex₀_val p‖ := by
      exact (le_div_iff₀ hap).2 (by simpa [mul_one] using hp_le)
    have : (1 : ℝ) ≤ ((4 * R) / ‖divisorZeroIndex₀_val p‖) ^ τ :=
      Real.one_le_rpow hbase hτ_nonneg
    have hdiv :
        ((4 * R) / ‖divisorZeroIndex₀_val p‖) ^ τ =
          (4 * R) ^ τ * (‖divisorZeroIndex₀_val p‖)⁻¹ ^ τ := by
      have h4 : 0 ≤ (4 * R : ℝ) := by nlinarith [le_of_lt hRpos]
      have ha : 0 ≤ (‖divisorZeroIndex₀_val p‖ : ℝ)⁻¹ := by positivity
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (Real.mul_rpow (x := (4 * R : ℝ))
          (y := (‖divisorZeroIndex₀_val p‖ : ℝ)⁻¹) (z := τ) h4 ha)
    have : (1 : ℝ) ≤ (4 * R) ^ τ * ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
      simpa [hdiv] using this
    exact this
  have hgeom :
      (small.card : ℝ) ≤ (4 * R) ^ τ * (∑ p ∈ small, ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
    simpa [Finset.mul_sum] using hgeom_sum
  have hsmall_le : (small.card : ℝ) ≤ (4 * R) ^ τ * Sτ := by
    exact hgeom.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hS_le : (4 * R) ^ τ * Sτ ≤ (4 * R) ^ τ * (Sτ + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have : (small.card : ℝ) ≤ (4 * R) ^ τ * (Sτ + 1) := hsmall_le.trans hS_le
  simpa [Sτ, add_comm, add_left_comm, add_assoc, mul_assoc] using this

lemma cartan_rpow_mul_le
    {τ R r : ℝ} (hRpos : 0 < R) (hrpos : 0 < r) (hR_le_r : R ≤ r) (hτ_nonneg : 0 ≤ τ) :
    (4 * R) ^ τ ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ := by
  have hR_le_1r : R ≤ 1 + r := by linarith [hR_le_r, le_of_lt hrpos]
  have hbase0 : 0 ≤ (4 * R : ℝ) := by nlinarith [le_of_lt hRpos]
  have : (4 * R) ^ τ ≤ (4 * (1 + r)) ^ τ := by
    refine Real.rpow_le_rpow hbase0 ?_ hτ_nonneg
    nlinarith [hR_le_1r]
  have hmul : (4 * (1 + r)) ^ τ = (4 : ℝ) ^ τ * (1 + r) ^ τ := by
    have h4 : 0 ≤ (4 : ℝ) := by norm_num
    have h1 : 0 ≤ (1 + r : ℝ) := by positivity
    simpa [mul_assoc] using
      (Real.mul_rpow (x := (4 : ℝ)) (y := (1 + r : ℝ)) (z := τ) h4 h1)
  simpa [hmul] using this

open Classical in
theorem cartan_sum_majorant_le
    {f : ℂ → ℂ} {m : ℕ} {τ R r : ℝ}
    (hRpos : 0 < R)
    (hrpos : 0 < r)
    (hR_le_r : R ≤ r)
    (hτ_nonneg : 0 ≤ τ)
    (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hsmall_fin : smallSet.Finite)
    (hsmallSet :
      smallSet = {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 4 * R})
    (hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) => ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ))
    (hr_phi :
      let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
      let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
      (∑ p ∈ small, CartanBound.φ (r / a p)) ≤ CartanBound.Cφ * (small.card : ℝ)) :
    let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
    letI : DecidableEq (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := Classical.decEq _
    let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
    let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p =>
        if p ∈ small then
          CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
        else
          (2 : ℝ) * (r / ap p) ^ τ
    let Sτ : ℝ := ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
    let Cprod : ℝ := cartanProductConstant m τ Sτ
    ∀ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)),
      (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
  classical
  intro small ap b Sτ Cprod s
  have hr : 0 ≤ r := le_of_lt hrpos
  have hSτ_nonneg : 0 ≤ Sτ :=
    tsum_nonneg (fun _ => Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)
  have hsmall_mem : ∀ p, p ∈ small ↔ p ∈ smallSet := by
    intro p
    simp [small, hsmall_fin.mem_toFinset]
  have hphi_sum :
      (∑ p ∈ small, CartanBound.φ (r / ap p)) ≤ CartanBound.Cφ * (small.card : ℝ) := by
    simpa [small, ap] using hr_phi
  have hb_nonneg : ∀ p, 0 ≤ b p := by
    simpa [ap, b] using (cartan_majorant_nonneg (f := f) (m := m) (τ := τ) (r := r) hr small)
  have hb_summable : Summable b := by
    simpa [ap, b] using
      (cartan_majorant_summable (f := f) (m := m) (τ := τ) (r := r) hr small hsumτ)
  have hsmall_norm : ∀ p ∈ small, ‖divisorZeroIndex₀_val p‖ ≤ 4 * R := by
    intro p hp
    have : p ∈ smallSet := (hsmall_mem p).1 hp
    simpa [hsmallSet] using this
  have hcard_le : (small.card : ℝ) ≤ (4 * R) ^ τ * (Sτ + 1) := by
    simpa [Sτ, mul_assoc, add_assoc, add_left_comm, add_comm] using
      (cartan_card_small_le (f := f) (τ := τ) (R := R) hRpos hτ_nonneg small hsmall_norm hsumτ)
  have hpowR : (4 * R) ^ τ ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ :=
    cartan_rpow_mul_le (τ := τ) (R := R) (r := r) hRpos hrpos hR_le_r hτ_nonneg
  have hcard_le' : (small.card : ℝ) ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1) := by
    have : (4 * R) ^ τ * (Sτ + 1) ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ * (Sτ + 1) := by
      exact mul_le_mul_of_nonneg_right hpowR (by linarith [hSτ_nonneg])
    exact le_trans hcard_le this
  have hb_tsum_le :
      (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b p) ≤ Cprod * (1 + r) ^ τ := by
    let bφ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then CartanBound.φ (r / ap p) else 0
    let b0 : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then (m : ℝ) else 0
    let bmτ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => if p ∈ small then (m : ℝ) * (r / ap p) ^ τ else 0
    let bt : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
      fun p => (2 : ℝ) * (r / ap p) ^ τ
    have hb_pointwise : ∀ p, b p ≤ bφ p + b0 p + bmτ p + bt p := by
      intro p
      by_cases hp : p ∈ small
      · have hbase : 0 ≤ r / ap p := div_nonneg hr (by positivity)
        have hx : 0 ≤ (r / ap p) ^ τ := Real.rpow_nonneg hbase τ
        have hpos : 0 ≤ (2 : ℝ) * (r / ap p) ^ τ := mul_nonneg (by norm_num) hx
        simp [b, bφ, b0, bmτ, bt, hp]
        nlinarith
      · simp [b, bφ, b0, bmτ, bt, hp]
    have hmaj_summ : Summable (fun p => bφ p + b0 p + bmτ p + bt p) := by
      have hbφ_summ : Summable bφ := by
        simpa [bφ] using summable_ite_mem_finset small (fun p => CartanBound.φ (r / ap p))
      have hb0_summ : Summable b0 := by
        simpa [b0] using summable_ite_mem_finset small (fun _ => (m : ℝ))
      have hbmτ_summ : Summable bmτ := by
        simpa [bmτ] using summable_ite_mem_finset small (fun p => (m : ℝ) * (r / ap p) ^ τ)
      have hbt_summ : Summable bt := by
        have hconst : Summable (fun p =>
            (2 : ℝ) * (r ^ τ) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :=
          hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
        refine hconst.congr ?_
        intro p
        simp [bt, ap, rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p,
          mul_assoc, mul_left_comm, mul_comm]
      have h' : Summable (fun p => bφ p + b0 p + (bmτ p + bt p)) :=
        (hbφ_summ.add hb0_summ).add (hbmτ_summ.add hbt_summ)
      simpa [add_assoc] using h'
    have htsum_le :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b p)
          ≤ ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p) :=
      (hasSum_le hb_pointwise hb_summable.hasSum hmaj_summ.hasSum)
    have htsum_bφ :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p)
          = ∑ p ∈ small, CartanBound.φ (r / ap p) := by
      classical
      simpa [bφ] using tsum_ite_mem_finset small (fun p => CartanBound.φ (r / ap p))
    have htsum_b0 :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p)
          = (m : ℝ) * (small.card : ℝ) := by
      classical
      have : (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p) = ∑ p ∈ small, (m : ℝ) := by
        simpa [b0] using tsum_ite_mem_finset small (fun _ => (m : ℝ))
      simp [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have htsum_bmτ :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
          = (m : ℝ) * ∑ p ∈ small, (r / ap p) ^ τ := by
      classical
      have :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
            = ∑ p ∈ small, (m : ℝ) * (r / ap p) ^ τ := by
        simpa [bmτ] using tsum_ite_mem_finset small (fun p => (m : ℝ) * (r / ap p) ^ τ)
      simp [this, Finset.mul_sum]
    have htsum_bt :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bt p)
          ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
      simpa [bt, ap, Sτ] using
        tsum_two_mul_rpow_div_norm_divisorZeroIndex₀_le (f := f) (τ := τ) hr hτ_nonneg
    have hsum_small_rpow_le :
        (∑ p ∈ small, (r / ap p) ^ τ) ≤ (Sτ + 1) * (1 + r) ^ τ := by
      simpa [ap, Sτ] using
        sum_rpow_div_norm_divisorZeroIndex₀_le (f := f) (τ := τ) small hr hτ_nonneg hsumτ
    have hm0 : 0 ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
    have hCφ : 0 ≤ CartanBound.Cφ := le_of_lt CartanBound.Cφ_pos
    have hS : 0 ≤ Sτ + 1 := by linarith [hSτ_nonneg]
    have htsum_majorant :
        (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
          ≤ (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1))
              * (1 + r) ^ τ := by
      have hφ_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p)
            ≤ CartanBound.Cφ * (small.card : ℝ) := by
        simpa [htsum_bφ] using hphi_sum
      have hb0_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p)
            ≤ (m : ℝ) * (small.card : ℝ) := by
        simp [htsum_b0]
      have hbmτ_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p) ≤
            (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have h0 :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
              ≤ (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_small_rpow_le hm0
          -- `hmul : m * (∑_{p∈small} ...) ≤ m * ((Sτ+1) * (1+r)^τ)`
          simpa [htsum_bmτ, mul_assoc, mul_left_comm, mul_comm] using hmul
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ τ :=
          Real.one_le_rpow (by norm_num) hτ_nonneg
        have hscale :
            (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
          have hnonneg : 0 ≤ (m : ℝ) * ((Sτ + 1) * (1 + r) ^ τ) := by
            have : 0 ≤ (Sτ + 1) * (1 + r) ^ τ := by positivity
            exact mul_nonneg hm0 this
          simpa [mul_assoc, mul_left_comm, mul_comm] using (mul_le_mul_of_nonneg_right h1 hnonneg)
        exact h0.trans hscale
      have hbt_le :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bt p)
            ≤ (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using htsum_bt
      have hsplit :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            = (∑' p, bφ p) + (∑' p, b0 p) + (∑' p, bmτ p) + (∑' p, bt p) := by
        classical
        have hbφ_summ : Summable bφ := by
          simpa [bφ] using summable_ite_mem_finset small (fun p => CartanBound.φ (r / ap p))
        have hb0_summ : Summable b0 := by
          simpa [b0] using summable_ite_mem_finset small (fun _ => (m : ℝ))
        have hbmτ_summ : Summable bmτ := by
          simpa [bmτ] using summable_ite_mem_finset small (fun p => (m : ℝ) * (r / ap p) ^ τ)
        have hbt_summ : Summable bt := by
          have hconst :
              Summable
                (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
                  (2 : ℝ) * (r ^ τ) * ((‖divisorZeroIndex₀_val p‖⁻¹ : ℝ) ^ τ)) :=
            hsumτ.mul_left ((2 : ℝ) * (r ^ τ))
          refine hconst.congr ?_
          intro p
          simp [bt, ap, rpow_div_norm_divisorZeroIndex₀_eq (f := f) (τ := τ) hr p,
            mul_assoc, mul_left_comm, mul_comm]
        exact tsum_add_four bφ b0 bmτ bt hbφ_summ hb0_summ hbmτ_summ hbt_summ
      have hcard_le'' :
          (small.card : ℝ) ≤ (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hcard_le'
      have hφ_le' :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p) ≤
            CartanBound.Cφ * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have : CartanBound.Cφ * (small.card : ℝ) ≤
            CartanBound.Cφ * ((4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          mul_le_mul_of_nonneg_left hcard_le'' hCφ
        exact hφ_le.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have hb0_le' :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p) ≤
            (m : ℝ) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ := by
        have : (m : ℝ) * (small.card : ℝ) ≤ (m : ℝ) * ((4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ) :=
          mul_le_mul_of_nonneg_left hcard_le'' hm0
        exact hb0_le.trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using this)
      have htsum_majorant' :
          (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (bφ p + b0 p + bmτ p + bt p))
            ≤ (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ := by
        rw [hsplit]
        set Y : ℝ := Sτ + 1 with hY
        set T : ℝ := (1 + r) ^ τ with hT
        have hφ_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bφ p)
              ≤ CartanBound.Cφ * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using hφ_le'
        have hb0_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b0 p)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using hb0_le'
        have hbmτ_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bmτ p)
              ≤ (m : ℝ) * (4 : ℝ) ^ τ * Y * T := by
          simpa [hY, hT, mul_assoc] using hbmτ_le
        have hbt_leY :
            (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), bt p) ≤ (2 : ℝ) * Y * T := by
          simpa [hY, hT, mul_assoc] using hbt_le
        have hmain :=
          cartan_majorant_four_term_bound
            (q := (4 : ℝ) ^ τ) hφ_leY hb0_leY hbmτ_leY hbt_leY
        simpa [Y, T, add_assoc] using hmain
      have hring :
          (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ * (Sτ + 1) * (1 + r) ^ τ
              + (2 : ℝ) * (Sτ + 1) * (1 + r) ^ τ
            = (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ := by
        exact cartan_majorant_add_two_factor
          ((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ) (Sτ + 1) ((1 + r) ^ τ)
      rw [← hring]
      exact htsum_majorant'
    have hCprod' :
        (((CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ + 2) * (Sτ + 1)) * (1 + r) ^ τ
          ≤ Cprod * (1 + r) ^ τ := by
      simpa [Cprod, cartanProductConstant, mul_assoc, mul_left_comm, mul_comm] using
        cartan_majorant_pad_two_to_three
          (A := (CartanBound.Cφ + (2 : ℝ) * m) * (4 : ℝ) ^ τ)
          (S := Sτ) (T := (1 + r) ^ τ) hS (by positivity)
    exact (le_trans (le_trans htsum_le htsum_majorant) hCprod')
  have hsum_fin_le :
      (∑ p ∈ s, b p) ≤ (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), b p) := by
    simpa using
      (Summable.sum_le_tsum (s := s) (f := b) (fun p _ => hb_nonneg p) hb_summable)
  exact hsum_fin_le.trans hb_tsum_le

end Complex.Hadamard

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
## Reusable product bounds by exponentials

This file collects small reusable algebra and infinite-product lemmas:

- bounding finite products by exponentials of finite sums;
- turning a uniform bound on finite partial products into a bound on the `HasProd` limit.
-/

@[expose] section

noncomputable section

open scoped BigOperators
open Filter Finset Real Topology

/-!
### Finite products bounded by `exp(sum)`
-/

lemma Finset.prod_le_exp_sum {α : Type} (s : Finset α) (a : α → ℝ) (b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hab : ∀ x ∈ s, a x ≤ Real.exp (b x)) :
    (∏ x ∈ s, a x) ≤ Real.exp (∑ x ∈ s, b x) := by
  calc
    (∏ x ∈ s, a x) ≤ ∏ x ∈ s, Real.exp (b x) := Finset.prod_le_prod₀ ha hab
    _ = Real.exp (∑ x ∈ s, b x) := by
      simpa using (Real.exp_sum (s := s) (f := b)).symm

/-!
### Infinite products: pass a bound on all partial products to the limit
-/

lemma hasProd_le_of_prod_le_exp {α : Type} {f : α → ℝ} {a : ℝ}
    (hf : HasProd f a (SummationFilter.unconditional α))
    {B : ℝ} (hB : ∀ s : Finset α, (∏ x ∈ s, f x) ≤ Real.exp B) :
    a ≤ Real.exp B :=
  hasProd_le_of_prod_le (L := (SummationFilter.unconditional α)) hf hB

lemma hasProd_inv_unconditional {α : Type} {fac : α → ℂ} {F : ℂ}
    (hfac : HasProd fac F (SummationFilter.unconditional α)) (hF : F ≠ 0) :
    HasProd (fun x => (fac x)⁻¹) (F⁻¹) (SummationFilter.unconditional α) := by
  change
    Tendsto (fun s : Finset α => ∏ x ∈ s, (fac x)⁻¹)
      (SummationFilter.unconditional α).filter (𝓝 (F⁻¹))
  have hprod :
      Tendsto (fun s : Finset α => ∏ x ∈ s, fac x)
        (SummationFilter.unconditional α).filter (𝓝 F) := by
    simpa [HasProd] using hfac
  have hinv :
      Tendsto (fun s : Finset α => (∏ x ∈ s, fac x)⁻¹)
        (SummationFilter.unconditional α).filter (𝓝 (F⁻¹)) :=
    hprod.inv₀ hF
  refine hinv.congr' (Filter.Eventually.of_forall ?_)
  intro s
  simp [Finset.prod_inv_distrib]

lemma hasProd_norm_inv_unconditional {α : Type} {fac : α → ℂ} {F : ℂ}
    (hfac : HasProd fac F (SummationFilter.unconditional α)) (hF : F ≠ 0) :
    HasProd (fun x => ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α) := by
  change
    Tendsto (fun s : Finset α => ∏ x ∈ s, ‖(fac x)⁻¹‖)
      (SummationFilter.unconditional α).filter (𝓝 ‖F⁻¹‖)
  have hnorm := (hasProd_inv_unconditional hfac hF).norm
  refine hnorm.congr' (Filter.Eventually.of_forall ?_)
  intro s
  simp [norm_inv, Finset.prod_inv_distrib]

lemma hasProd_norm_inv_le_exp_of_pointwise_le_exp {α : Type} {fac : α → ℂ} {F : ℂ}
    (hfac : HasProd fac F (SummationFilter.unconditional α))
    (b : α → ℝ) (B : ℝ)
    (hterm : ∀ x, ‖(fac x)⁻¹‖ ≤ Real.exp (b x))
    (hsum : ∀ s : Finset α, (∑ x ∈ s, b x) ≤ B) :
    ‖F⁻¹‖ ≤ Real.exp B := by
  by_cases hF : F = 0
  · subst hF
    simpa using exp_nonneg B
  have hnorm :
      HasProd (fun x => ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α) :=
    hasProd_norm_inv_unconditional hfac hF
  have hprod : ∀ s : Finset α, (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp B := by
    intro s
    have h0 : ∀ x ∈ s, 0 ≤ ‖(fac x)⁻¹‖ := by intro _ _; positivity
    have h1 : (∏ x ∈ s, ‖(fac x)⁻¹‖) ≤ Real.exp (∑ x ∈ s, b x) := by
      refine Finset.prod_le_exp_sum s (a := fun x => ‖(fac x)⁻¹‖) (b := b) h0 ?_
      intro x hx
      simpa using hterm x
    have h2 : Real.exp (∑ x ∈ s, b x) ≤ Real.exp B :=
      Real.exp_le_exp.2 (hsum s)
    exact h1.trans h2
  exact hasProd_le_of_prod_le_exp hnorm hprod

end
end

section
/-
Copied from PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
released under Apache 2.0 license as described in the file Vendor/PNT/LICENSE.
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Borel-Carathéodory estimates on closed balls

This file gives a closed-ball variant of Borel-Carathéodory for functions normalized at the
origin.  The form is convenient for growth estimates in finite-order complex analysis.
-/

@[expose] section

open Metric

namespace Complex

/-- Variant of `borelCaratheodory_zero` for a uniform bound on a closed ball and `‖z‖ ≤ r`. -/
public theorem borelCaratheodory_zero_closedBall {f : ℂ → ℂ} {M r R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) R))
    (hr : 0 < r) (hlt : r < R) (hM : 0 < M) (hf0 : f 0 = 0)
    (hf_re : ∀ w, ‖w‖ ≤ R → (f w).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := lt_trans hr hlt
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hlt
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    intro w hw
    have hw' : w ∈ Metric.closedBall (0 : ℂ) R := ball_subset_closedBall hw
    exact (hf w hw').differentiableAt.differentiableWithinAt
  have hf_map : Set.MapsTo f (Metric.ball (0 : ℂ) R) {w | w.re ≤ M} := by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact hf_re w hw'.le
  have hbc :=
    borelCaratheodory_zero hM hf_diff hf_map hR hz_ball hf0
  have hzR : ‖z‖ < R := by
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    exact hz_ball
  have hmono : ‖z‖ / (R - ‖z‖) ≤ r / (R - r) := by
    have hrden : 0 < R - r := sub_pos.mpr hlt
    have hden : 0 < R - ‖z‖ := sub_pos.mpr hzR
    rw [div_le_div_iff₀ hden hrden]
    nlinarith [hz, norm_nonneg z]
  have hM' : 0 ≤ 2 * M := mul_nonneg (by norm_num) (le_of_lt hM)
  calc ‖f z‖
      ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hbc
    _ ≤ 2 * M * (r / (R - r)) := by
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hmono hM'
    _ = 2 * M * r / (R - r) := by ring

end Complex

end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/


/-!
## Zero-free entire functions of polynomial growth are `exp` of a polynomial

This is the final “exp(poly)” step in Hadamard factorization:
if `H` is entire and has no zeros, then a polynomial-type growth bound of the form
`‖H z‖ ≤ exp (C * (1 + ‖z‖) ^ n)` forces `H = exp (P)` for a polynomial `P` with `P.natDegree ≤ n`.

## Main results

* `Complex.Hadamard.zero_free_polynomial_growth_is_exp_poly`

-/

@[expose] section

noncomputable section

namespace Complex
namespace Hadamard

open Complex Real BigOperators Finset Set Filter Topology Metric

open scoped Topology

/-!
### Main lemma: `H = exp(P)` with degree control
-/

/-- A zero-free entire function with polynomial growth is `exp` of a polynomial. -/
theorem zero_free_polynomial_growth_is_exp_poly {H : ℂ → ℂ} {n : ℕ}
    (hH : Differentiable ℂ H)
    (h_nonzero : ∀ z, H z ≠ 0)
    (h_bound : ∃ C > 0, ∀ z, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ n)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, H z = Complex.exp (Polynomial.eval z P) := by
  classical
  rcases h_bound with ⟨C, hCpos, hC⟩
  let L : ℂ → ℂ := fun z => deriv H z / H z
  have hderivH : Differentiable ℂ (deriv H) := by
    intro z
    exact ((hH.analyticAt z).deriv).differentiableAt
  have hL : Differentiable ℂ L := by
    simpa [L] using! (hderivH.div hH h_nonzero)
  let h : ℂ → ℂ := fun z => Complex.wedgeIntegral (0 : ℂ) z L
  have hh_deriv : ∀ z, HasDerivAt h (L z) z := by
    intro z
    let r : ℝ := ‖z‖ + 1
    have hrpos : 0 < r := by
      dsimp [r]; linarith [norm_nonneg z]
    have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
      have : dist z (0 : ℂ) < r := by simp [r, dist_zero_right]
      simpa [Metric.mem_ball] using this
    have hconserv : Complex.IsConservativeOn L (Metric.ball (0 : ℂ) r) :=
      (hL.differentiableOn).isConservativeOn
    have hcont : ContinuousOn L (Metric.ball (0 : ℂ) r) :=
      hL.continuous.continuousOn
    simpa [h, r] using hconserv.hasDerivAt_wedgeIntegral (f_cont := hcont) (hz := hz_ball)
  have hh : Differentiable ℂ h := fun z => (hh_deriv z).differentiableAt
  have hderiv_h : ∀ z, deriv h z = L z := fun z => (hh_deriv z).deriv
  let k : ℂ → ℂ := fun z => h z + Complex.log (H 0)
  have hk : Differentiable ℂ k := hh.add_const (Complex.log (H 0))
  have hk_exp : ∀ z, H z = Complex.exp (k z) := by
    let F : ℂ → ℂ := fun z => Complex.exp (k z) / H z
    have hF_deriv : ∀ z, deriv F z = 0 := by
      intro z
      have hH_has : HasDerivAt H (deriv H z) z := (hH z).hasDerivAt
      have hk_has : HasDerivAt k (L z) z := by
        have hh_has : HasDerivAt h (L z) z := hh_deriv z
        simpa [k, L] using hh_has.add_const (Complex.log (H 0))
      have hExp : HasDerivAt (fun w => Complex.exp (k w)) (Complex.exp (k z) * L z) z :=
        (HasDerivAt.cexp hk_has)
      have hDiv := (HasDerivAt.div hExp hH_has (h_nonzero z))
      have :
          deriv F z =
            ((Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z) / (H z) ^ 2 := by
        simpa [F] using! hDiv.deriv
      rw [this]
      have hnum :
          (Complex.exp (k z) * L z) * H z - Complex.exp (k z) * deriv H z = 0 := by
        dsimp [L]
        field_simp [h_nonzero z]
        ring
      simp [hnum]
    have hF_diff : Differentiable ℂ F := (hk.cexp).div hH h_nonzero
    have hF_const : ∀ z, F z = F 0 := by
      intro z
      exact is_const_of_deriv_eq_zero hF_diff hF_deriv z 0
    have hF0 : F 0 = 1 := by
      have hh0 : h 0 = 0 := by simp [h, Complex.wedgeIntegral]
      have hk0 : k 0 = Complex.log (H 0) := by simp [k, hh0]
      have hH0 : H 0 ≠ 0 := h_nonzero 0
      simp [F, hk0, Complex.exp_log hH0, hH0]
    intro z
    have : F z = 1 := by simpa [hF0] using (hF_const z)
    have hHz : H z ≠ 0 := h_nonzero z
    have : Complex.exp (k z) / H z = 1 := by simpa [F] using this
    have : Complex.exp (k z) = H z := by
      field_simp [hHz] at this
      simpa using this
    exact this.symm
  have hk_re_bound : ∀ z, (k z).re ≤ C * (1 + ‖z‖) ^ n := by
    intro z
    have hHz : H z ≠ 0 := h_nonzero z
    have hpos : 0 < ‖H z‖ := norm_pos_iff.mpr hHz
    have hlog_le : Real.log ‖H z‖ ≤ C * (1 + ‖z‖) ^ n := by
      have := Real.log_le_log hpos (hC z)
      simpa [Real.log_exp] using this
    have hlog_eq : Real.log ‖H z‖ = (k z).re := by
      have : ‖H z‖ = Real.exp (k z).re := by
        simpa [hk_exp z] using (Complex.norm_exp (k z))
      calc
        Real.log ‖H z‖ = Real.log (Real.exp (k z).re) := by simp [this]
        _ = (k z).re := by simp
    simpa [hlog_eq] using hlog_le
  have hk_iteratedDeriv_eq_zero : ∀ m : ℕ, n < m → iteratedDeriv m k 0 = 0 := by
    intro m hm
    have hm' : 0 < (m - n : ℕ) := Nat.sub_pos_of_lt hm
    have hmne : m - n ≠ 0 := (Nat.pos_iff_ne_zero.1 hm')
    let f : ℂ → ℂ := fun z => k z - k 0
    have hf : Differentiable ℂ f := hk.sub_const (k 0)
    have hf0 : f 0 = 0 := by simp [f]
    have hf_re_bound : ∀ R : ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R → (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
      intro R hRpos z hzR
      have hkz : (k z).re ≤ C * (1 + ‖z‖) ^ n := hk_re_bound z
      have hkz' : (k z).re ≤ C * (1 + R) ^ n := by
        have h1 : (1 + ‖z‖ : ℝ) ≤ 1 + R := by linarith
        have hpow : (1 + ‖z‖ : ℝ) ^ n ≤ (1 + R) ^ n :=
          pow_le_pow_left₀ (by linarith [norm_nonneg z]) h1 n
        exact hkz.trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hCpos))
      have hRe0 : -(k 0).re ≤ ‖k 0‖ := by
        have habs : |(k 0).re| ≤ ‖k 0‖ := Complex.abs_re_le_norm (k 0)
        have hneg : -(k 0).re ≤ |(k 0).re| := by simpa using (neg_le_abs (k 0).re)
        exact hneg.trans habs
      have : (f z).re ≤ C * (1 + R) ^ n + ‖k 0‖ := by
        have : (f z).re = (k z).re - (k 0).re := by simp [f, sub_eq_add_neg]
        nlinarith [this, hkz', hRe0]
      exact this
    have hf_bound_on_ball : ∀ R : ℝ, 0 < R →
        ∀ z, ‖z‖ ≤ R / 2 → ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
      intro R hRpos z hz
      have hR2pos : 0 < R / 2 := by nlinarith
      have hlt : R / 2 < R := by nlinarith
      have hMpos : 0 < (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        have : 0 ≤ C * (1 + R) ^ n := by
          refine mul_nonneg (le_of_lt hCpos) ?_
          exact pow_nonneg (by linarith) _
        nlinarith [this, norm_nonneg (k 0)]
      have hf_anal : AnalyticOnNhd ℂ f (Metric.closedBall 0 R) := by
        intro w _hw
        exact (hf.analyticAt w)
      have hf_re : ∀ w, ‖w‖ ≤ R → (f w).re ≤ (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        intro w hw
        have := hf_re_bound R hRpos w hw
        linarith
      have hf_bc :=
        borelCaratheodory_zero_closedBall (f := f) (r := R / 2) (R := R)
          (M := (C * (1 + R) ^ n + ‖k 0‖ + 1))
          hf_anal hR2pos hlt hMpos hf0 hf_re (z := z) hz
      have hconst :
          2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) * (R / 2) / (R - R / 2)
            = 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        field_simp [hRpos.ne'] ; ring
      simpa [hconst] using hf_bc
    have hCauchy : ∀ R : ℝ, 0 < R →
        ‖iteratedDeriv m f 0‖ ≤
          (m.factorial : ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m := by
      intro R hRpos
      have hR2pos : 0 < R / 2 := by nlinarith
      have hf_diffCont : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) (R / 2)) := hf.diffContOnCl
      have hbound_sphere :
          ∀ z ∈ Metric.sphere (0 : ℂ) (R / 2),
            ‖f z‖ ≤ 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1) := by
        intro z hz
        have hz' : ‖z‖ ≤ R / 2 := by
          simpa [Metric.mem_sphere, dist_zero_right] using (le_of_eq hz)
        exact hf_bound_on_ball R hRpos z hz'
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n := m) (c := (0 : ℂ))
          (R := R / 2) (C := 2 * (C * (1 + R) ^ n + ‖k 0‖ + 1))
          (hR := hR2pos) hf_diffCont hbound_sphere)
    have hf_iter_eq : iteratedDeriv m f 0 = 0 := by
      by_contra hne
      have ha : 0 < ‖iteratedDeriv m f 0‖ := norm_pos_iff.2 hne
      let RHS : ℝ → ℝ := fun R =>
        (m.factorial : ℝ) * (2 * (C * (1 + R) ^ n + ‖k 0‖ + 1)) / (R / 2) ^ m
      have hle_RHS : ∀ R : ℝ, 0 < R → ‖iteratedDeriv m f 0‖ ≤ RHS R := by
        intro R hRpos
        simpa [RHS] using hCauchy R hRpos
      have hRHS_tendsto : Tendsto RHS atTop (𝓝 0) := by
        let K : ℝ := ‖k 0‖ + 1
        have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le n) hm
        have hm0 : m ≠ 0 := ne_of_gt hmpos
        have hratio : Tendsto (fun R : ℝ => R ^ n / (R / 2) ^ m) atTop (𝓝 0) := by
          have hident :
              (fun R : ℝ => R ^ n / (R / 2) ^ m) = fun R : ℝ => (2 : ℝ) ^ m * (R ^ n / R ^ m) := by
            funext R
            simp [div_eq_mul_inv, mul_pow, mul_assoc, mul_comm]
          have hmain : Tendsto (fun R : ℝ => R ^ n / R ^ m) atTop (𝓝 0) := by
            have hp : m - n ≠ 0 := (Nat.pos_iff_ne_zero.1 (Nat.sub_pos_of_lt hm))
            have hmain' : Tendsto (fun R : ℝ => (R ^ (m - n))⁻¹) atTop (𝓝 0) := by
              simpa using (tendsto_pow_neg_atTop (𝕜 := ℝ) (n := m - n) hp)
            have hEq : (fun R : ℝ => (R ^ (m - n))⁻¹) =ᶠ[atTop] fun R : ℝ => R ^ n / R ^ m := by
              have hEq' : (fun R : ℝ => R ^ n / R ^ m) =ᶠ[atTop] fun R : ℝ => (R ^ (m - n))⁻¹ := by
                filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
                have hle : n ≤ m := le_of_lt hm
                have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hle
                have hn0 : R ^ n ≠ 0 := pow_ne_zero n hR
                calc
                  R ^ n / R ^ m = R ^ n / R ^ (n + (m - n)) := by simp [hm_eq]
                  _ = R ^ n * ((R ^ (m - n))⁻¹ * (R ^ n)⁻¹) := by
                        simp [pow_add, div_eq_mul_inv, mul_comm]
                  _ = (R ^ (m - n))⁻¹ := by
                        ring_nf
                        simp [hn0]
              exact hEq'.symm
            exact Filter.Tendsto.congr' hEq hmain'
          have : Tendsto (fun R : ℝ => (2 : ℝ) ^ m * (R ^ n / R ^ m)) atTop (𝓝 ((2 : ℝ) ^ m * 0)) :=
            tendsto_const_nhds.mul hmain
          simpa [hident] using this
        have hinv : Tendsto (fun R : ℝ => ((R / 2) ^ m)⁻¹) atTop (𝓝 0) := by
          have hdiv : Tendsto (fun R : ℝ => R / 2) atTop atTop :=
            (tendsto_id.atTop_div_const (r := (2 : ℝ)) (by norm_num : (0 : ℝ) < 2))
          have hpow : Tendsto (fun R : ℝ => (R / 2) ^ m) atTop atTop :=
            (Filter.tendsto_pow_atTop (α := ℝ) (n := m) hm0).comp hdiv
          simpa using! hpow.inv_tendsto_atTop
        have hdiv : Tendsto (fun R : ℝ => (1 + R) / R) atTop (𝓝 (1 : ℝ)) := by
          have hinv' : Tendsto (fun R : ℝ => (R : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
          have hadd : Tendsto (fun R : ℝ => (1 : ℝ) + (R : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
            simpa using (tendsto_const_nhds.add hinv')
          have hEq : (fun R : ℝ => (1 + R) / R) =ᶠ[atTop] fun R : ℝ => (1 : ℝ) + (R : ℝ)⁻¹ := by
            filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
            field_simp [hR]; ring
          exact Filter.Tendsto.congr' hEq.symm hadd
        have hdiv_pow : Tendsto (fun R : ℝ => ((1 + R) / R) ^ n) atTop (𝓝 (1 : ℝ)) := by
          simpa using (hdiv.pow n)
        have hone_add_ratio :
            Tendsto (fun R : ℝ => (1 + R) ^ n / (R / 2) ^ m) atTop (𝓝 (0 : ℝ)) := by
          have hEq :
              (fun R : ℝ => (1 + R) ^ n / (R / 2) ^ m)
                =ᶠ[atTop] fun R : ℝ => ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m) := by
            filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
            have hRpow : (R ^ n : ℝ) ≠ 0 := pow_ne_zero n hR
            have hident :
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m) = (1 + R) ^ n / (R / 2) ^ m := by
              calc
                ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m)
                    = ((1 + R) ^ n / R ^ n) * (R ^ n / (R / 2) ^ m) := by
                        simp [div_pow]
                _ = ((1 + R) ^ n * R ^ n) / (R ^ n * (R / 2) ^ m) := by
                        simp [div_mul_div_comm, mul_comm]
                _ = ((1 + R) ^ n * R ^ n) / ((R / 2) ^ m * R ^ n) := by
                        simp [mul_comm]
                _ = (1 + R) ^ n / (R / 2) ^ m := by
                        simpa [mul_assoc, mul_comm, mul_left_comm] using
                          (mul_div_mul_right (a := (1 + R) ^ n) (b := (R / 2) ^ m) hRpow)
            exact hident.symm
          have hmul :
              Tendsto
                (fun R : ℝ => ((1 + R) / R) ^ n * (R ^ n / (R / 2) ^ m))
                atTop (𝓝 (0 : ℝ)) := by
            simpa [mul_zero] using (hdiv_pow.mul hratio)
          exact Filter.Tendsto.congr' hEq.symm hmul
        have h1 : Tendsto (fun R : ℝ => C * ((1 + R) ^ n / (R / 2) ^ m)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hone_add_ratio)
        have h2 : Tendsto (fun R : ℝ => K * ((R / 2) ^ m)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hinv)
        have hsum :
            Tendsto
              (fun R : ℝ => C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹)
              atTop (𝓝 0) := by
          simpa using (h1.add h2)
        have hrew :
            (fun R : ℝ => (C * (1 + R) ^ n + K) / (R / 2) ^ m)
              = fun R : ℝ => C * ((1 + R) ^ n / (R / 2) ^ m) + K * ((R / 2) ^ m)⁻¹ := by
          funext R
          simp [div_eq_mul_inv, mul_add, mul_assoc, mul_comm]
        have hbase : Tendsto (fun R : ℝ => (C * (1 + R) ^ n + K) / (R / 2) ^ m) atTop (𝓝 0) := by
          simpa [hrew] using hsum
        have hconst :
            Tendsto (fun _ : ℝ => (m.factorial : ℝ) * (2 : ℝ)) atTop
              (𝓝 ((m.factorial : ℝ) * (2 : ℝ))) := tendsto_const_nhds
        have hmul : Tendsto (fun R : ℝ => ((m.factorial : ℝ) * (2 : ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m)) atTop (𝓝 0) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using (hconst.mul hbase)
        have hRHS_rw : RHS = fun R : ℝ => ((m.factorial : ℝ) * (2 : ℝ)) *
              ((C * (1 + R) ^ n + K) / (R / 2) ^ m) := by
          funext R
          dsimp [RHS, K]
          ring_nf
        simpa [hRHS_rw] using hmul
      have hsmall : ∀ᶠ R in atTop, RHS R < ‖iteratedDeriv m f 0‖ / 2 :=
        (tendsto_order.1 hRHS_tendsto).2 _ (half_pos ha)
      have hle_eventually : ∀ᶠ R in atTop, ‖iteratedDeriv m f 0‖ ≤ RHS R := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hRpos
        exact hle_RHS R hRpos
      rcases (hle_eventually.and hsmall).exists with ⟨R, hle, hlt⟩
      have : ‖iteratedDeriv m f 0‖ < ‖iteratedDeriv m f 0‖ :=
        (lt_of_le_of_lt hle hlt).trans (half_lt_self ha)
      exact lt_irrefl _ this
    have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le n) hm
    have hm0 : m ≠ 0 := ne_of_gt hmpos
    have hkcd : ContDiffAt ℂ (↑m) k (0 : ℂ) := (hk.analyticAt 0).contDiffAt
    have hccd : ContDiffAt ℂ (↑m) (fun _ : ℂ => k 0) (0 : ℂ) := contDiffAt_const
    have hsub :
        iteratedDeriv m f 0 =
          iteratedDeriv m k 0 - iteratedDeriv m (fun _ : ℂ => k 0) 0 := by
      simpa [f] using! (iteratedDeriv_sub (n := m) (x := (0 : ℂ)) hkcd hccd)
    have hconst0 : iteratedDeriv m (fun _ : ℂ => k 0) 0 = 0 := by
      simp [iteratedDeriv_const, hm0]
    have hf_eq : iteratedDeriv m f 0 = iteratedDeriv m k 0 := by
      simp [hsub, hconst0]
    simpa [hf_eq] using hf_iter_eq
  let P : Polynomial ℂ :=
    ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)
  have hPdeg : P.natDegree ≤ n := by
    have hnat :
        P.natDegree ≤
          Finset.fold max 0
            (fun m : ℕ =>
              (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)) := by
      simpa [P, Function.comp] using
        (Polynomial.natDegree_sum_le (s := Finset.range (n + 1))
          (f := fun m : ℕ =>
            Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)))
    have hfold :
        Finset.fold max 0
            (fun m : ℕ =>
              (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
            (Finset.range (n + 1)) ≤ n := by
      refine (Finset.fold_max_le (f := fun m : ℕ =>
        (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree)
        (b := 0) (s := Finset.range (n + 1)) (c := n)).2 ?_
      refine ⟨Nat.zero_le n, ?_⟩
      intro m hm
      have hmon :
          (Polynomial.monomial m ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0)).natDegree ≤ m :=
        Polynomial.natDegree_monomial_le _
      have hm_le : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
      exact hmon.trans hm_le
    exact hnat.trans hfold
  have hk_poly : ∀ z, k z = Polynomial.eval z P := by
    intro z
    have htaylor := Complex.taylorSeries_eq_of_entire' (c := (0 : ℂ)) (z := z) hk
    have htail : ∀ m : ℕ, m ∉ Finset.range (n + 1) →
        ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m) = 0 := by
      intro m hm'
      have hmgt : n < m := by
        have : n + 1 ≤ m := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hm')
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) this
      have hz : iteratedDeriv m k 0 = 0 := hk_iteratedDeriv_eq_zero m hmgt
      simp [hz]
    have htsum :
        (∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m)
          = ∑ m ∈ Finset.range (n + 1), (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m := by
      simpa [sub_zero] using (tsum_eq_sum (s := Finset.range (n + 1)) htail)
    have hfinite :
        k z = ∑ m ∈ Finset.range (n + 1), (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * z ^ m := by
      calc
        k z = ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0 * (z - 0) ^ m := by
          simpa using htaylor.symm
        _ = _ := htsum
    have hEval :
        Polynomial.eval z P =
          ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0) := by
      classical
      change Polynomial.eval₂ (RingHom.id ℂ) z P = _
      let φ : Polynomial ℂ →+* ℂ := Polynomial.eval₂RingHom (RingHom.id ℂ) z
      change φ P = _
      simp [P, φ, Polynomial.eval₂_monomial, mul_comm]
    have hfinite' :
        k z = ∑ m ∈ Finset.range (n + 1), z ^ m * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m k 0) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hfinite
    simpa [hEval] using hfinite'
  refine ⟨P, hPdeg, ?_⟩
  intro z
  have : H z = Complex.exp (k z) := by simp [hk_exp z]
  simp [this, hk_poly z]

end Hadamard
end Complex

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/


/-!
## Growth of functions of the form `exp (P.eval z)`

This file contains auxiliary estimates used in “degree integrality” arguments: if `exp (P.eval)`
satisfies a growth bound with exponent `ρ`, then `P.natDegree ≤ ⌊ρ⌋`.


## Main results

* `Complex.Hadamard.natDegree_le_floor_of_growth_exp_eval`
* `Complex.Hadamard.natDegree_le_floor_of_exp_eval_norm_bound` : exponential norm bound implies
  degree bound

-/

@[expose] section

noncomputable section

namespace Complex
namespace Hadamard

open Complex Real BigOperators Finset Set Filter Topology Metric

open scoped Topology

open Polynomial

/-!
### Integer-order obstruction for `exp (P.eval)`

If `exp (P.eval)` satisfied a growth bound with exponent `ρ < natDegree P`, then along a suitable
ray we get `log (1 + ‖exp (P z)‖) ≳ ‖z‖ ^ natDegree P`, contradicting the assumed exponent `ρ`.
This is the “degree is an integer” upgrade used to get `≤ ⌊ρ⌋` rather than a ceiling-type bound.
-/

private lemma exists_pow_eq_complex {n : ℕ} (hn : 0 < n) (w : ℂ) : ∃ z : ℂ, z ^ n = w := by
  classical
  by_cases hw : w = 0
  · subst hw
    refine ⟨0, ?_⟩
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp [hn0]
  · refine ⟨Complex.exp (Complex.log w / n), ?_⟩
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    calc
      (Complex.exp (Complex.log w / n)) ^ n
          = Complex.exp ((n : ℂ) * (Complex.log w / n)) := by
              simpa using (Complex.exp_nat_mul (Complex.log w / n) n).symm
      _ = Complex.exp (Complex.log w) := by
            have : (n : ℂ) * (Complex.log w / n) = Complex.log w := by
              field_simp [hn0]
            simp [this]
      _ = w := by simpa using (Complex.exp_log hw)

private lemma mul_conj_div_norm (a : ℂ) (ha : a ≠ 0) :
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ)) = (‖a‖ : ℂ) := by
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnorm_ne : (‖a‖ : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hnorm_pos)
  have hmul : a * (starRingEnd ℂ) a = (Complex.normSq a : ℂ) :=
    Complex.mul_conj a
  have hcast : (Complex.normSq a : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (Complex.normSq_eq_norm_sq a)
  have hdiv : ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) = (‖a‖ : ℂ) := by
    have : ((‖a‖ ^ 2 : ℝ) : ℂ) = (‖a‖ : ℂ) * (‖a‖ : ℂ) := by
      simp [pow_two]
    calc
      ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ)
          = ((‖a‖ : ℂ) * (‖a‖ : ℂ)) / (‖a‖ : ℂ) := by simp [this]
      _ = (‖a‖ : ℂ) := by
            field_simp [hnorm_ne]
  calc
    a * ((starRingEnd ℂ) a / (‖a‖ : ℂ))
        = (a * (starRingEnd ℂ) a) / (‖a‖ : ℂ) := by
            simp [div_eq_mul_inv, mul_assoc]
    _ = (Complex.normSq a : ℂ) / (‖a‖ : ℂ) := by simp [hmul]
    _ = ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ) := by simp [hcast]
    _ = (‖a‖ : ℂ) := hdiv

-- The proof uses a reasonably heavy asymptotic/estimates argument; we raise the heartbeat limit.
private lemma exists_z_norm_eq_re_eval_ge
    (P : Polynomial ℂ) (hn : 0 < P.natDegree) :
    ∃ R0 : ℝ, 0 < R0 ∧
      ∀ R : ℝ, R0 ≤ R →
        ∃ z : ℂ, ‖z‖ = R ∧
          (‖P.leadingCoeff‖ / 2) * R ^ P.natDegree ≤ (P.eval z).re := by
  classical
  set n : ℕ := P.natDegree
  have hn0 : 0 < n := hn
  have hP0 : P ≠ 0 := by
    intro h0
    simp [n, h0] at hn0
  have hLC : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  set a : ℂ := P.leadingCoeff
  have ha : a ≠ 0 := hLC
  have hnorm_a_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set wtarget : ℂ := (starRingEnd ℂ) a / (‖a‖ : ℂ)
  have hwtarget_norm : ‖wtarget‖ = (1 : ℝ) := by
    calc
      ‖wtarget‖ = ‖(starRingEnd ℂ) a‖ / ‖(‖a‖ : ℂ)‖ := by
        simp [wtarget]
      _ = ‖a‖ / ‖a‖ := by simp
      _ = (1 : ℝ) := by
        field_simp [hnorm_a_pos.ne']
  rcases exists_pow_eq_complex (n := n) hn0 (w := wtarget) with ⟨w, hw⟩
  have hw_norm : ‖w‖ = (1 : ℝ) := by
    have hpow : (‖w‖ : ℝ) ^ n = 1 := by
      have := congrArg (fun z : ℂ => ‖z‖) hw
      simpa [norm_pow, hwtarget_norm] using this
    have hn0' : n ≠ 0 := Nat.ne_of_gt hn0
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hn0').1 hpow
  set S : ℝ := ∑ i ∈ Finset.range n, ‖P.coeff i‖
  set R0 : ℝ := max 1 (2 * S / ‖a‖)
  refine ⟨R0, ?_, ?_⟩
  · have : (0 : ℝ) < (1 : ℝ) := by norm_num
    exact lt_of_lt_of_le this (le_max_left _ _)
  · intro R hR
    have hR_ge1 : (1 : ℝ) ≤ R := by
      exact le_trans (le_max_left _ _) hR
    have hR_nonneg : 0 ≤ R := le_trans (by norm_num) hR_ge1
    set z : ℂ := (R : ℂ) * w
    have hz_norm : ‖z‖ = R := by
      have : ‖z‖ = |R| * ‖w‖ := by
        simp [z]
      simp [this, hw_norm, abs_of_nonneg hR_nonneg]
    have h_eval : P.eval z =
        (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n := by
      have hsum : P.eval z = ∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i := by
        have : P.natDegree + 1 = n + 1 := by simp [n]
        simpa [this] using (Polynomial.eval_eq_sum_range (p := P) z)
      have hsplit :
          (∑ i ∈ Finset.range (n + 1), P.coeff i * z ^ i)
            = (∑ i ∈ Finset.range n, P.coeff i * z ^ i) + P.coeff n * z ^ n := by
        simpa using (Finset.sum_range_succ (f := fun i => P.coeff i * z ^ i) n)
      exact hsum.trans hsplit
    have h_lower_norm :
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ S * R ^ (n - 1) := by
      have h1 :
          ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := by
        simpa using (norm_sum_le (Finset.range n) (fun i => P.coeff i * z ^ i))
      have hterm : ∀ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ ≤ ‖P.coeff i‖ * R ^ (n - 1) := by
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hi_le : i ≤ n - 1 := Nat.le_pred_of_lt hi_lt
        have hzpow : ‖z‖ ^ i ≤ R ^ (n - 1) := by
          have hmono : ‖z‖ ^ i ≤ ‖z‖ ^ (n - 1) :=
            pow_le_pow_right₀ (by simpa [hz_norm] using hR_ge1) hi_le
          simpa [hz_norm] using hmono
        calc
          ‖P.coeff i * z ^ i‖ = ‖P.coeff i‖ * ‖z‖ ^ i := by
            simp [norm_pow]
          _ ≤ ‖P.coeff i‖ * R ^ (n - 1) := by
            exact mul_le_mul_of_nonneg_left hzpow (norm_nonneg _)
      have h2 :
          ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1) := by
        exact Finset.sum_le_sum (fun i hi => hterm i hi)
      have h3 :
          (∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1))
            = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1) := by
        simp [Finset.sum_mul]
      have hsum_le : (∑ i ∈ Finset.range n, ‖P.coeff i‖) ≤ S := by
        simp [S]
      calc
        ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * z ^ i‖ := h1
        _ ≤ ∑ i ∈ Finset.range n, ‖P.coeff i‖ * R ^ (n - 1) := h2
        _ = (∑ i ∈ Finset.range n, ‖P.coeff i‖) * R ^ (n - 1) := h3
        _ ≤ S * R ^ (n - 1) := by
              exact mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hR_nonneg _)
    have h_lead_re : (P.coeff n * z ^ n).re = ‖a‖ * R ^ n := by
      have hw_pow : w ^ n = wtarget := hw
      have ha_mul : a * w ^ n = (‖a‖ : ℂ) := by
        have : a * w ^ n = a * wtarget := by simp [hw_pow]
        simpa [wtarget, a] using (this.trans (mul_conj_div_norm a ha))
      have hz_pow : z ^ n = ((R : ℂ) ^ n) * (w ^ n) := by
        simp [z, mul_pow, mul_comm]
      have hcoeffn : P.coeff n = a := by simp [a, n, Polynomial.coeff_natDegree]
      have hreR : ∀ m : ℕ, (((R : ℂ) ^ m).re) = R ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            simp [pow_succ, ih, mul_re]
      calc
        (P.coeff n * z ^ n).re
            = (a * z ^ n).re := by simp [hcoeffn]
        _ = (a * (((R : ℂ) ^ n) * (w ^ n))).re := by simp [hz_pow]
        _ = (((R : ℂ) ^ n) * (a * (w ^ n))).re := by
              ring_nf
        _ = (((R : ℂ) ^ n) * (‖a‖ : ℂ)).re := by simp [ha_mul]
        _ = (((R : ℂ) ^ n).re) * ‖a‖ := by
              simp [mul_re]
        _ = (R ^ n) * ‖a‖ := by simp [hreR n]
        _ = ‖a‖ * R ^ n := by ring
    refine ⟨z, hz_norm, ?_⟩
    have hre_lower : (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re
        ≥ -‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have habs : |(∑ i ∈ Finset.range n, P.coeff i * z ^ i).re|
          ≤ ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        Complex.abs_re_le_norm _
      have := neg_le_of_abs_le habs
      simpa using this
    have hre_main :
        (P.eval z).re ≥ (P.coeff n * z ^ n).re - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ := by
      have : (P.eval z).re =
          (∑ i ∈ Finset.range n, P.coeff i * z ^ i).re + (P.coeff n * z ^ n).re := by
        simp [h_eval, add_comm]
      linarith [this, hre_lower]
    have hR_ge_R0 : R0 ≤ R := hR
    have hR_ge : 2 * S / ‖a‖ ≤ R := le_trans (le_max_right _ _) hR_ge_R0
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR_ge1
    have hR_nonneg' : 0 ≤ R := le_of_lt hRpos
    have hn_ge1 : 1 ≤ n := Nat.succ_le_of_lt hn0
    have hlower_le : S * R ^ (n - 1) ≤ (‖a‖ / 2) * R ^ n := by
      have ha_pos : 0 < ‖a‖ := hnorm_a_pos
      have hS_le : S ≤ (‖a‖ / 2) * R := by
        have : 2 * S ≤ ‖a‖ * R := by
          have := (mul_le_mul_of_nonneg_left hR_ge (by linarith [ha_pos.le] : (0 : ℝ) ≤ ‖a‖))
          have hne : (‖a‖ : ℝ) ≠ 0 := ne_of_gt ha_pos
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hne] using this
        have : S ≤ (‖a‖ * R) / 2 := by linarith
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have : S * R ^ (n - 1) ≤ (‖a‖ / 2) * R * R ^ (n - 1) := by
        have hpow_nonneg : 0 ≤ R ^ (n - 1) := pow_nonneg hR_nonneg' _
        exact mul_le_mul_of_nonneg_right hS_le hpow_nonneg
      have hRR : R * R ^ (n - 1) = R ^ n := by
        have : n = (n - 1) + 1 := by
          exact (Nat.sub_add_cancel hn_ge1).symm
        rw [this, pow_succ]
        ring_nf; grind
      simpa [mul_assoc, hRR] using this
    have hfinal_re :
        (‖a‖ / 2) * R ^ n ≤ (P.eval z).re := by
      have hlower' : ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (‖a‖ / 2) * R ^ n := by
        exact h_lower_norm.trans hlower_le
      have hlead : (P.coeff n * z ^ n).re = ‖a‖ * R ^ n := by simpa [a] using h_lead_re
      have hre_main' :
          (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ ≤ (P.eval z).re := by
        simpa [hlead] using hre_main
      have hsub :
          (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤
            (‖a‖ * R ^ n) - ‖∑ i ∈ Finset.range n, P.coeff i * z ^ i‖ :=
        sub_le_sub_left hlower' (‖a‖ * R ^ n)
      have hsim : (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n = (‖a‖ / 2) * R ^ n := by ring
      have : (‖a‖ * R ^ n) - (‖a‖ / 2) * R ^ n ≤ (P.eval z).re :=
        hsub.trans hre_main'
      simpa [hsim] using this
    simpa [a, n] using hfinal_re

/-- If `exp (P.eval z)` satisfies a polynomial-type growth bound of exponent `ρ`,
then `P.natDegree ≤ ⌊ρ⌋`. -/
theorem natDegree_le_floor_of_growth_exp_eval
    {ρ : ℝ} (hρ : 0 ≤ ρ) (P : Polynomial ℂ)
    (hgrowth :
      ∃ C > 0, ∀ z : ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    P.natDegree ≤ Nat.floor ρ := by
  classical
  by_cases hdeg : P.natDegree = 0
  · simp [hdeg]
  · have hnpos : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg
    rcases exists_z_norm_eq_re_eval_ge (P := P) hnpos with ⟨R0, hR0pos, hray⟩
    rcases hgrowth with ⟨C, hCpos, hC⟩
    have hLCpos : 0 < ‖P.leadingCoeff‖ := by
      have hP0 : P ≠ 0 := by
        intro h0
        simp [h0] at hdeg
      have : P.leadingCoeff ≠ 0 := (Polynomial.leadingCoeff_ne_zero).2 hP0
      exact norm_pos_iff.2 this
    let c : ℝ := ‖P.leadingCoeff‖ / 2
    have hcpos : 0 < c := by
      have : (0 : ℝ) < (2 : ℝ) := by norm_num
      exact (div_pos hLCpos this)
    have hn_le_real : (P.natDegree : ℝ) ≤ ρ := by
      by_contra hnlt
      have hnlt' : ρ < (P.natDegree : ℝ) := lt_of_not_ge hnlt
      let δ : ℝ := (P.natDegree : ℝ) - ρ
      have hδ : 0 < δ := sub_pos.2 hnlt'
      let K0 : ℝ := (C * (2 : ℝ) ^ ρ) / c
      have hK0 : ∃ R1, ∀ R ≥ R1, K0 + 1 ≤ R ^ δ := by
        have h : ∀ᶠ R in (atTop : Filter ℝ), K0 + 1 ≤ R ^ δ :=
          (tendsto_atTop.mp (tendsto_rpow_atTop hδ)) (K0 + 1)
        rcases (eventually_atTop.1 h) with ⟨R1, hR1⟩
        exact ⟨R1, hR1⟩
      rcases hK0 with ⟨R1, hR1⟩
      set R : ℝ := max (max R0 1) R1
      have hR_ge_R0 : R0 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      have hR_ge1 : (1 : ℝ) ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
      have hR_ge_R1 : R1 ≤ R := le_max_right _ _
      have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR_ge1
      have hRδ : K0 + 1 ≤ R ^ δ := hR1 R hR_ge_R1
      rcases hray R hR_ge_R0 with ⟨z, hz_norm, hz_re⟩
      have hlog_lower :
          (P.eval z).re ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) := by
        have hpos : 0 < ‖Complex.exp (Polynomial.eval z P)‖ := by
          simp
        have hle :
            ‖Complex.exp (Polynomial.eval z P)‖ ≤
              1 + ‖Complex.exp (Polynomial.eval z P)‖ := by
          linarith [norm_nonneg (Complex.exp (Polynomial.eval z P))]
        have hlog_le : Real.log ‖Complex.exp (Polynomial.eval z P)‖
            ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          Real.log_le_log hpos hle
        have hlog_eq : Real.log ‖Complex.exp (Polynomial.eval z P)‖ = (P.eval z).re := by
          simp [Complex.norm_exp]
        simpa [hlog_eq] using hlog_le
      have hlog_upper :
          Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ ρ :=
        hC z
      have hmain : c * R ^ (P.natDegree : ℝ) ≤ C * (1 + R) ^ ρ := by
        have hz_re' : c * R ^ P.natDegree ≤ (P.eval z).re := by
          simpa [c] using hz_re
        have hz_re'' : c * R ^ (P.natDegree : ℝ) ≤ (P.eval z).re := by
          simpa [Real.rpow_natCast, c] using hz_re'
        have : c * R ^ (P.natDegree : ℝ) ≤ Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) :=
          hz_re''.trans hlog_lower
        have : c * R ^ (P.natDegree : ℝ) ≤ C * (1 + ‖z‖) ^ ρ :=
          this.trans hlog_upper
        simpa [hz_norm] using this
      have h1R_le : (1 + R : ℝ) ≤ R * 2 := by linarith
      have hpow1 : (1 + R : ℝ) ^ ρ ≤ (R * 2) ^ ρ :=
        Real.rpow_le_rpow (by linarith [hR_pos.le]) h1R_le hρ
      have hR2 : (R * 2) ^ ρ = R ^ ρ * (2 : ℝ) ^ ρ := by
        have hRnonneg : 0 ≤ R := le_of_lt hR_pos
        have h2nonneg : 0 ≤ (2 : ℝ) := by norm_num
        simpa [mul_assoc] using (Real.mul_rpow hRnonneg h2nonneg (z := ρ))
      have hmain' : c * R ^ (P.natDegree : ℝ) ≤ C * (R ^ ρ * (2 : ℝ) ^ ρ) := by
        have := le_trans hmain (mul_le_mul_of_nonneg_left hpow1 (le_of_lt hCpos))
        simpa [hR2, mul_assoc, mul_left_comm, mul_comm] using this
      have hRρ_pos : 0 < R ^ ρ := Real.rpow_pos_of_pos hR_pos _
      have hRρ_ne : (R ^ ρ : ℝ) ≠ 0 := ne_of_gt hRρ_pos
      have hdiv :
          (c * R ^ (P.natDegree : ℝ)) / (R ^ ρ) ≤ C * (2 : ℝ) ^ ρ := by
        have h :=
            div_le_div_of_nonneg_right hmain' (le_of_lt hRρ_pos)
        have hRhs : (C * (R ^ ρ * (2 : ℝ) ^ ρ)) / (R ^ ρ) = C * (2 : ℝ) ^ ρ := by
          field_simp [hRρ_ne]
        simpa [hRhs, mul_assoc, mul_left_comm, mul_comm] using h
      have hRsub : R ^ δ = R ^ (P.natDegree : ℝ) / R ^ ρ := by
        simpa [δ] using (Real.rpow_sub hR_pos (P.natDegree : ℝ) ρ)
      have hRδ_le : c * (R ^ δ) ≤ C * (2 : ℝ) ^ ρ := by
        have hLhs : c * (R ^ δ) = (c * R ^ (P.natDegree : ℝ)) / (R ^ ρ) := by
          simp [hRsub, div_eq_mul_inv, mul_left_comm, mul_comm]
        simpa [hLhs] using hdiv
      have hRδ_le' : R ^ δ ≤ K0 := by
        have : R ^ δ ≤ (C * (2 : ℝ) ^ ρ) / c := by
          refine (le_div_iff₀ hcpos).2 ?_
          simpa [mul_assoc, mul_left_comm, mul_comm] using hRδ_le
        simpa [K0] using this
      have : K0 + 1 ≤ K0 := le_trans hRδ (le_trans hRδ_le' (le_rfl))
      exact (not_lt_of_ge this) (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1))
    exact (Nat.le_floor_iff hρ).2 hn_le_real

/-- A norm bound for `exp (P z)` gives the corresponding polynomial degree bound. -/
theorem natDegree_le_floor_of_exp_eval_norm_bound {τ : ℝ} (hτ : 0 ≤ τ) (P : Polynomial ℂ)
    (hbound :
      ∃ C > 0, ∀ z : ℂ,
        ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) :
    P.natDegree ≤ Nat.floor τ := by
  rcases hbound with ⟨C, hCpos, hC⟩
  have hlog_growth :
      ∃ C > 0, ∀ z : ℂ,
        Real.log (1 + ‖Complex.exp (Polynomial.eval z P)‖) ≤ C * (1 + ‖z‖) ^ τ :=
    Real.log_growth_of_norm_le_exp_mul_rpow
      (f := fun z : ℂ => Complex.exp (Polynomial.eval z P))
      (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ
      (fun z => by linarith [norm_nonneg z]) hC
  exact natDegree_le_floor_of_growth_exp_eval (ρ := τ) hτ P hlog_growth

end Hadamard
end Complex

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Hadamard factorization from a logarithmic growth bound

Assembles the Hadamard quotient, divisor summability, Cartan bounds, and exponential-polynomial
growth into `hadamard_factorization_of_growth`. The pipeline is:

1. `Summability` — Jensen / `logCounting` bounds imply divisor-indexed product convergence
2. `HadamardFactorization` — entire zero-free Hadamard quotient `H = f / (z^k · ∏ E_m)`
3. This file — Cartan circle bounds on `H`, then `zero_free_polynomial_growth_is_exp_poly`
4. `Order` — upgrade to `EntireOfOrderAtMost` and genus `⌊ρ⌋`

All products use `divisorCanonicalProduct` centered at `0` with multiplicities from
`MeromorphicOn.divisor`.

Compared with Tao's proof of the finite-order Hadamard theorem, this file replaces the
good-circle averaging argument by Cartan radius and product bounds.  The purpose is the same:
obtain sufficiently many circles on which the canonical product is not too small, so the zero-free
Hadamard quotient has polynomial exponential growth.  Thus the route is:
Jensen/zero counting (Tao Theorem 2 and Proposition 8) → canonical-product convergence (forward
Exercise 19 input) → Cartan minimum-modulus alternative to the good-circle step → finite-order
Hadamard (Theorem 22).

## Main results

* `hadamard_factorization_of_growth` : entire `f` with log-growth of order `ρ` is a Weierstrass
  product times `exp(P)`
* `zero_free_polynomial_growth_is_exp_poly` (in `ExpPoly`) : the Hadamard quotient is `exp(P)`
* Cartan bounds use `Complex.norm_le_of_mem_ball_of_forall_sphere_norm_le` from `AbsMax`

## References

* [tao246bComplexAnalysis], Theorem 22 for the finite-order Hadamard factorization strategy
* [boas1954] and [levin1980] for Weierstrass factors, canonical products, and the classical
  Hadamard product theorem
-/

@[expose] section

noncomputable section

open Set Filter Asymptotics
open scoped Topology BigOperators

namespace Complex.Hadamard

/-- A Cartan radius avoiding the norms of all zeros in a ball gives a zero-free sphere. -/
lemma no_zero_on_sphere_of_norm_image_avoid
    {f : ℂ → ℂ} (hentire : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    {B r : ℝ} (hrpos : 0 < r) (hr_le_B : r ≤ B)
    (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (hsmall_fin : smallSet.Finite)
    (hsmallSet :
      smallSet = {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ B})
    (hr_not_bad :
      let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
      let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
      r ∉ small.image a) :
    ∀ u : ℂ, ‖u‖ = r → f u ≠ 0 := by
  classical
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  let bad : Finset ℝ := small.image a
  have hr_not_bad' : r ∉ bad := by
    simpa [bad, small, a] using hr_not_bad
  have hr_not :
      ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        ‖divisorZeroIndex₀_val p‖ ≤ B → r ≠ ‖divisorZeroIndex₀_val p‖ := by
    intro p hpB hEq
    have hp_small : p ∈ small := by
      have hp_mem : p ∈ smallSet := by
        simpa [hsmallSet] using hpB
      simpa [small] using (hsmall_fin.mem_toFinset.2 hp_mem)
    have : r ∈ bad := Finset.mem_image.2 ⟨p, hp_small, by simpa [a] using hEq.symm⟩
    exact (hr_not_bad' this).elim
  exact no_zero_on_sphere_of_forall_val_norm_ne (f := f) hentire hnot
    (B := B) (r := r) hrpos hr_le_B hr_not

/-- On a Cartan-admissible circle, the denominator in the Hadamard quotient is not too small. -/
theorem norm_inv_hadamardDenominator_le_exp_on_cartan_circle
    {f : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ}
    (hmρ : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (hτ_lt : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) :
    let Sτ : ℝ :=
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
    let Cprod : ℝ := cartanProductConstant m τ Sτ
    ∀ {R r : ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R →
      ∀ (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
        (hsmall_fin : smallSet.Finite),
        smallSet =
            {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
              ‖divisorZeroIndex₀_val p‖ ≤ 4 * R} →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         r ∉ small.image a) →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         (∑ p ∈ small, (1 : ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card : ℝ)) →
        ∀ u : ℂ, ‖u‖ = r →
          ‖(u ^ analyticOrderNatAt f 0 *
              divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
            ≤ Real.exp (Cprod * (1 + r) ^ τ) := by
  classical
  intro Sτ Cprod R r hRpos hRle hR_le_r hr_le_2R smallSet hsmall_fin
    hsmallSet hr_not_bad hr_phi u hur
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  let bad : Finset ℝ := small.image a
  have hr_not_bad' : r ∉ bad := by
    simpa [bad, small, a] using hr_not_bad
  have hr1 : (1 : ℝ) ≤ r := le_trans hRle hR_le_r
  have hpow_inv_le1 : ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ ≤ 1 :=
    Complex.norm_inv_pow_le_one_of_one_le_norm u (analyticOrderNatAt f 0) (by simpa [hur] using hr1)
  let fac : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => weierstrassFactor m (u / divisorZeroIndex₀_val p)
  have hloc :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (w : ℂ) =>
          weierstrassFactor m (w / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hprod :
      HasProd fac (divisorCanonicalProduct m f (Set.univ : Set ℂ) u) :=
    hloc.hasProd (by simp : u ∈ (Set.univ : Set ℂ))
  let ap : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  have : DecidablePred (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) => p ∈ small) :=
    Classical.decPred _
  let b : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p =>
      if hp : p ∈ small then
        CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)
      else
        (2 : ℝ) * (r / ap p) ^ τ
  have hterm : ∀ p, ‖(fac p)⁻¹‖ ≤ Real.exp (b p) := by
    intro p
    by_cases hp : p ∈ small
    · have hval_ne : r ≠ ap p := by
        intro hEq
        have : r ∈ bad := by
          refine Finset.mem_image.2 ⟨p, hp, ?_⟩
          simp [ap, a, hEq]
        exact (hr_not_bad' this).elim
      have hval0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
      have hmτ : (m : ℝ) ≤ τ := le_trans hmρ (le_of_lt hτ)
      have hnear :
          ‖(weierstrassFactor m (u / divisorZeroIndex₀_val p))⁻¹‖
            ≤ Real.exp (CartanBound.φ (r / ap p) + (m : ℝ) * (1 + (r / ap p) ^ τ)) := by
        simpa [ap] using
          (norm_inv_weierstrassFactor_le_exp_near (m := m) (τ := τ) (r := r)
              (u := u) (a := divisorZeroIndex₀_val p)
              (hur := hur) (ha := hval0) (hr := by simpa [ap] using hval_ne) hmτ)
      simpa [fac, b, hp] using hnear
    · have hlarge : (4 * R : ℝ) < ap p := by
        have : ¬ap p ≤ 4 * R := by
          intro hle
          have : p ∈ small := by
            have hp_mem : p ∈ smallSet := by
              simpa [hsmallSet, ap] using hle
            simpa [small] using (hsmall_fin.mem_toFinset.2 hp_mem)
          exact hp this
        exact lt_of_not_ge this
      have hz' : ‖u / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) :=
        norm_div_le_half_of_norm_le_of_two_mul_lt (z := u) (a := divisorZeroIndex₀_val p)
          (R := 2 * R) (by nlinarith [hRpos]) (by rw [hur]; exact hr_le_2R)
          (by nlinarith [hlarge])
      have hτ_le : τ ≤ (m + 1 : ℝ) := le_of_lt hτ_lt
      have hfar :
          ‖(weierstrassFactor m (u / divisorZeroIndex₀_val p))⁻¹‖ ≤
            Real.exp ((2 : ℝ) * (r / ap p) ^ τ) := by
        simpa [ap] using
          (norm_inv_weierstrassFactor_le_exp_far (m := m) (τ := τ) (r := r)
              (u := u) (a := divisorZeroIndex₀_val p)
              (hur := hur) (ha := divisorZeroIndex₀_val_ne_zero p) (hz := hz') hτ_le)
      simpa [fac, b, hp] using hfar
  have hb_le :
      ∀ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)),
        (∑ p ∈ s, b p) ≤ Cprod * (1 + r) ^ τ := by
    intro s
    simpa [small, ap, b, Sτ, Cprod, a, hsmallSet] using
      (Complex.Hadamard.cartan_sum_majorant_le (f := f) (m := m) (τ := τ) (R := R) (r := r)
        (hRpos := hRpos) (hrpos := lt_of_lt_of_le hRpos hR_le_r)
        (hR_le_r := hR_le_r) (hτ_nonneg := hτ_nonneg)
        (smallSet := smallSet) (hsmall_fin := hsmall_fin) (hsmallSet := hsmallSet)
        (hsumτ := hsumτ)
        (hr_phi := by
          simpa [small, a, one_mul] using hr_phi)
        s)
  have hcprod_inv :
      ‖(divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖ ≤
        Real.exp (Cprod * (1 + r) ^ τ) := by
    refine hasProd_norm_inv_le_exp_of_pointwise_le_exp
      (α := divisorZeroIndex₀ f (Set.univ : Set ℂ)) (fac := fac)
      (F := divisorCanonicalProduct m f (Set.univ : Set ℂ) u)
      hprod (b := b) (B := Cprod * (1 + r) ^ τ) ?_ ?_
    · exact hterm
    · intro s
      exact hb_le s
  have hmul :
      ‖(u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        =
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
        ‖(divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖ := by
    simp [mul_inv_rev, mul_comm]
  rw [hmul]
  have :
      ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ *
          ‖(divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ 1 * Real.exp (Cprod * (1 + r) ^ τ) :=
    mul_le_mul hpow_inv_le1 hcprod_inv (by positivity) (by positivity)
  simpa using this

/-- On a Cartan-admissible circle, the Hadamard quotient is exponentially bounded. -/
theorem hadamardQuotient_norm_le_exp_on_cartan_circle
    {f H : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ} {Cf : ℝ}
    (hmρ : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (hτ_lt : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ) (hentire : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (hsumτ : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ))
    (hf_boundτ : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ))
    (hfactor : ∀ z : ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) z) :
    let Sτ : ℝ :=
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
    let Cprod : ℝ := cartanProductConstant m τ Sτ
    ∀ {R r : ℝ}, 0 < R → 1 ≤ R → R ≤ r → r ≤ 2 * R → 0 < r →
      ∀ (smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
        (hsmall_fin : smallSet.Finite),
        smallSet =
            {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
              ‖divisorZeroIndex₀_val p‖ ≤ 4 * R} →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         r ∉ small.image a) →
        (let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
         let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
          fun p => ‖divisorZeroIndex₀_val p‖
         (∑ p ∈ small, (1 : ℝ) * CartanBound.φ (r / a p)) ≤
          CartanBound.Cφ * (small.card : ℝ)) →
        ∀ u : ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
  classical
  intro Sτ Cprod R r hRpos hRle hR_le_r hr_le_2R hrpos smallSet hsmall_fin
    hsmallSet hr_not_bad hr_phi u hur
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  let bad : Finset ℝ := small.image a
  have hr_not_bad' : r ∉ bad := by
    simpa [bad, small, a] using hr_not_bad
  have hden_eq :
      f u =
        H u * (u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hfactor u)
  have hfu_ne : f u ≠ 0 := by
    have hr_le_4R : r ≤ 4 * R := by nlinarith [hr_le_2R, hRpos]
    exact no_zero_on_sphere_of_norm_image_avoid (f := f) hentire hnot
      (B := 4 * R) (r := r) hrpos hr_le_4R smallSet hsmall_fin hsmallSet
      (by simpa [small, a] using hr_not_bad) u hur
  have hden_ne :
      (u ^ analyticOrderNatAt f 0 *
        divisorCanonicalProduct m f (Set.univ : Set ℂ) u) ≠ 0 := by
    intro hden0
    have : f u = 0 := by simpa [hden0] using hden_eq
    exact hfu_ne this
  have hHu :
      H u =
        f u / (u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u) := by
    exact eq_div_of_mul_eq hden_ne (Eq.symm hden_eq)
  have hf_u : ‖f u‖ ≤ Real.exp (Cf * (1 + r) ^ τ) := by
    simpa [hur] using hf_boundτ u
  have hden_inv :
      ‖(u ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cprod * (1 + r) ^ τ) := by
    simpa [Sτ, Cprod] using
      (norm_inv_hadamardDenominator_le_exp_on_cartan_circle
        (f := f) (ρ := ρ) (τ := τ) (m := m)
        hmρ hτ hτ_lt hτ_nonneg h_sum hsumτ
        (R := R) (r := r) hRpos hRle hR_le_r hr_le_2R
        smallSet hsmall_fin hsmallSet
        (by simpa [small, a] using hr_not_bad)
        (by simpa [small, a, one_mul] using hr_phi)
        u hur)
  have :
      ‖H u‖ ≤
        ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖ := by
    have :
        ‖H u‖ =
          ‖f u /
            (u ^ analyticOrderNatAt f 0 *
              divisorCanonicalProduct m f (Set.univ : Set ℂ) u)‖ := by
      simp [hHu]
    simp [div_eq_mul_inv, norm_inv, this]
  have hmul :
      ‖f u‖ *
          ‖(u ^ analyticOrderNatAt f 0 *
            divisorCanonicalProduct m f (Set.univ : Set ℂ) u)⁻¹‖
        ≤ Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ) :=
    mul_le_mul hf_u hden_inv (by positivity) (by positivity)
  have hexp :
      Real.exp (Cf * (1 + r) ^ τ) * Real.exp (Cprod * (1 + r) ^ τ)
        = Real.exp ((Cf + Cprod) * (1 + r) ^ τ) := by
    simp [Real.exp_add, add_mul, add_comm]
  have : ‖H u‖ ≤ Real.exp ((Cf + Cprod) * (1 + r) ^ τ) :=
    (this.trans hmul).trans_eq hexp
  have hslack :
      Real.exp ((Cf + Cprod) * (1 + r) ^ τ) ≤
        Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    refine Real.exp_le_exp.2 ?_
    have hnn : 0 ≤ (1 + r) ^ τ := by positivity
    nlinarith
  exact this.trans hslack

/-- The Hadamard quotient inherits a finite-order exponential norm bound. -/
theorem hadamardQuotient_norm_le_exp_rpow_of_growth {f H : ℂ → ℂ} {ρ τ : ℝ} {m : ℕ}
    (hρ : 0 ≤ ρ) (hmρ : (m : ℝ) ≤ ρ) (hτ : ρ < τ) (hτ_lt : τ < (m + 1 : ℝ))
    (hτ_nonneg : 0 ≤ τ) (hentire : Differentiable ℂ f) (hH_entire : Differentiable ℂ H)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    (hfactor : ∀ z : ℂ,
      f z =
        H z * z ^ analyticOrderNatAt f 0 *
          divisorCanonicalProduct m f (Set.univ : Set ℂ) z) :
    ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
  rcases hgrowth with ⟨Cf, hCfpos, hCf⟩
  have hsumτ :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ) (τ := τ)
      hρ hτ hentire hnot ⟨Cf, hCfpos, hCf⟩
  let Sτ : ℝ := ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have hSτ_nonneg : 0 ≤ Sτ := tsum_nonneg fun _ =>
    Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  let Cprod : ℝ := cartanProductConstant m τ Sτ
  have hCprod_nonneg : 0 ≤ Cprod := by
    simpa [Cprod] using cartanProductConstant_nonneg (m := m) (τ := τ) hSτ_nonneg
  have hf_boundτ : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ) :=
    Real.norm_le_exp_mul_rpow_of_log_growth
      (f := f) (r := fun z : ℂ => 1 + ‖z‖) (C := Cf) (ρ := ρ) (τ := τ)
      hCfpos.le (fun z => by linarith [norm_nonneg z]) (le_of_lt hτ) hCf
  refine ⟨(Cf + Cprod + 10) * (3 : ℝ) ^ τ, by
    have h3τ : 0 < (3 : ℝ) ^ τ := by positivity
    nlinarith [hCfpos, hCprod_nonneg, h3τ], ?_⟩
  intro z
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hRle : (1 : ℝ) ≤ R := le_max_right _ _
  let smallSet : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    {p | ‖divisorZeroIndex₀_val p‖ ≤ 4 * R}
  have hsmall_fin : smallSet.Finite := by
    have : Metric.closedBall (0 : ℂ) (4 * R) ⊆ (Set.univ : Set ℂ) := by simp
    simpa [smallSet] using
      (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
        (B := 4 * R) this)
  let small : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := hsmall_fin.toFinset
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ := fun p => ‖divisorZeroIndex₀_val p‖
  have ha_pos : ∀ p ∈ small, 0 < a p := by
    intro p hp
    exact norm_pos_iff.2 (divisorZeroIndex₀_val_ne_zero p)
  let bad : Finset ℝ := small.image a
  rcases CartanBound.exists_radius_Ioc_sum_mul_phi_div_le_Cφ_mul_sum_avoid
      (s := small) (w := fun _ => (1 : ℝ)) (a := a)
      (hw := by intro _ _; norm_num) (ha := ha_pos) (bad := bad) (R := R) hRpos with
    ⟨r, hr_mem, hr_not_bad, hr_phi⟩
  have hR_le_r : R ≤ r := le_of_lt hr_mem.1
  have hr_le_2R : r ≤ 2 * R := hr_mem.2
  have hrpos : 0 < r := lt_of_lt_of_le hRpos hR_le_r
  have hcircle :
      ∀ u : ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    simpa [Sτ, Cprod] using
      (hadamardQuotient_norm_le_exp_on_cartan_circle
        (f := f) (H := H) (ρ := ρ) (τ := τ) (m := m) (Cf := Cf)
        hmρ hτ hτ_lt hτ_nonneg hentire hnot h_sum hsumτ hf_boundτ hfactor
        (R := R) (r := r) hRpos hRle hR_le_r hr_le_2R hrpos
        smallSet hsmall_fin (by rfl)
        (by simpa [small, a, bad] using hr_not_bad)
        (by simpa [small, a, one_mul, Finset.sum_const, nsmul_eq_mul] using hr_phi))
  have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (le_max_left _ _) hr_mem.1
  have hball :
      ‖H z‖ ≤ Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ) := by
    exact Complex.norm_le_of_mem_ball_of_forall_sphere_norm_le hH_entire hrpos hz_ball hcircle
  have hr_le_3 : 1 + r ≤ 3 * (1 + ‖z‖) := by
    exact Real.one_add_le_three_mul_one_add_of_le_two_mul_max (norm_nonneg z)
      (by simpa [R] using hr_le_2R)
  have hmain :
      Real.exp ((Cf + Cprod + 10) * (1 + r) ^ τ)
        ≤ Real.exp (((Cf + Cprod + 10) * (3 : ℝ) ^ τ) * (1 + ‖z‖) ^ τ) := by
    have hnn : 0 ≤ (Cf + Cprod + 10) := by nlinarith [le_of_lt hCfpos, hCprod_nonneg]
    exact Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul hnn (by norm_num)
      (by linarith [le_of_lt hrpos]) (by positivity) hτ_nonneg hr_le_3
  simpa [mul_assoc] using hball.trans hmain

/-- Hadamard factorization from a global logarithmic growth bound.

The minimum-modulus step in this proof is supplied by the Cartan circle bounds above; this is an
alternative to Tao's good-circle averaging step, with the same role in bounding the zero-free
Hadamard quotient. -/
theorem hadamard_factorization_of_growth {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hentire : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z := by
  set m : ℕ := Nat.floor ρ
  have h_sum :
      Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
    simpa [m] using
      (summable_norm_inv_pow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
        hρ hentire hnot hgrowth)
  rcases exists_entire_nonzero_hadamardQuotient (m := m) (f := f) hentire hnot h_sum with
    ⟨H, hH_entire, hH_ne, hfactor⟩
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, hτ_lt, hτ_nonneg, hfloorτ'⟩
  have hfloorτ : Nat.floor τ = m := by
    simpa [m] using hfloorτ'
  have hτ_lt_m : τ < (m + 1 : ℝ) := by
    simpa [m] using hτ_lt
  have hτ_lt_nat : τ < ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hτ_lt_m
  have hmρ : (m : ℝ) ≤ ρ := by
    have := Nat.floor_le hρ
    simpa [m] using this
  have hH_bound_rpow :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) :=
    hadamardQuotient_norm_le_exp_rpow_of_growth (f := f) (H := H) (ρ := ρ) (τ := τ)
      (m := m) hρ hmρ hτ hτ_lt hτ_nonneg hentire hH_entire hnot h_sum hgrowth hfactor
  have hH_growth_nat :
      ∃ C > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (m + 1)) := by
    exact Real.exists_norm_le_exp_mul_pow_of_rpow_bound
      (f := H) (r := fun z : ℂ => 1 + ‖z‖)
      (fun z => by linarith [norm_nonneg z]) hτ_lt_nat hH_bound_rpow
  rcases zero_free_polynomial_growth_is_exp_poly (H := H) (n := m + 1)
      hH_entire hH_ne hH_growth_nat with
    ⟨P, hPn, hHP⟩
  have hPnat : P.natDegree ≤ m := by
    have hbound :
        ∃ C > 0, ∀ z : ℂ,
          ‖Complex.exp (Polynomial.eval z P)‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
      rcases hH_bound_rpow with ⟨C, hCpos, hC⟩
      exact ⟨C, hCpos, fun z => by simpa [hHP z] using (hC z)⟩
    have := natDegree_le_floor_of_exp_eval_norm_bound hτ_nonneg P hbound
    simpa [hfloorτ] using this
  refine ⟨P, ?_, ?_⟩
  · have : P.degree ≤ m := Polynomial.degree_le_of_natDegree_le hPnat
    simpa [m] using this
  · intro z
    have hH' : H z = Complex.exp (Polynomial.eval z P) := by simpa using (hHP z)
    simpa [hH', mul_assoc, mul_left_comm, mul_comm, m] using (hfactor z)

end Complex.Hadamard

end
end

section
/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Hadamard factorization for finite-order entire functions

Upgrades `hadamard_factorization_of_growth` to the finite-order formulation via
`EntireOfOrderAtMost` and sequence- or divisor-indexed canonical products.

The growth input is routed through a midpoint exponent `τ` with `⌊τ⌋ = ⌊ρ⌋` so genus
`⌊ρ⌋` matches Tao's Weierstrass factor degree.

This file proves the finite-order Hadamard factorization theorem, corresponding to
[tao246bComplexAnalysis], Theorem 22.  The sequence-indexed theorem below packages the same
factorization after choosing an enumeration of the nonzero divisor indices.

## Main results

* `hadamard_factorization_of_order` : `f = exp(P) · z^k · ∏' E_m(z/a)`
* `hadamard_factorization_of_order_sequence` : sequence-indexed reindexing of the zero divisor
* `hadamard_factorization_of_order_centered` : arbitrary-center form, derived by translation
* `EntireOfOrderAtMost` : order at most `ρ` in the `ε`-family sense

## References

* [tao246bComplexAnalysis], Theorem 22
* [boas1954] and [levin1980] for the classical finite-order Hadamard product theorem, including
  genus `⌊ρ⌋` for functions of order at most `ρ`
-/

@[expose] section

noncomputable section

open Set Filter Asymptotics
open scoped Topology BigOperators

namespace Complex.Hadamard




/-- An entire function has order at most `ρ` if it satisfies the `ε`-family growth bound used in
this formalization.

For every `ε > 0`, the norm is bounded by an exponential of order `ρ + ε`. This formulation is
the convenient finite-order input for the Jensen/counting estimates used in the Hadamard
factorization pipeline. -/
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))

namespace EntireOfOrderAtMost

theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1

theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε


/-- A finite-order bound gives a logarithmic growth bound at any larger exponent. -/
theorem exists_log_growth {ρ τ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hτ : ρ < τ) (hτ_nonneg : 0 ≤ τ) :
    ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (sub_pos.2 hτ) with ⟨C, hCpos, hC⟩
  have hnorm : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    intro z
    simpa [sub_add_cancel] using (hC z)
  exact Real.log_growth_of_norm_le_exp_mul_rpow (f := f)
    (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ_nonneg
    (fun z => by linarith [norm_nonneg z]) hnorm



/-- A nontrivial finite-order entire function has the summability needed for the genus
`⌊ρ⌋` divisor canonical product. -/
theorem summable_norm_inv_pow_divisorZeroIndex₀ {ρ : ℝ} {f : ℂ → ℂ}
    (h : EntireOfOrderAtMost ρ f) (hρ : 0 ≤ ρ) (hnot : ∃ z : ℂ, f z ≠ 0) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, _hτ_lt, hτ_nonneg, hfloorτ⟩
  have hgrowthτ :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    h.exists_log_growth hτ hτ_nonneg
  have hsummable :=
    summable_norm_inv_pow_divisorZeroIndex₀_of_growth
      (f := f) (ρ := τ) hτ_nonneg h.differentiable hnot hgrowthτ
  simpa [hfloorτ] using hsummable

end EntireOfOrderAtMost

theorem hadamard_factorization_of_order {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (horder : EntireOfOrderAtMost ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z := by
  classical
  let hentire : Differentiable ℂ f := horder.differentiable
  set m : ℕ := Nat.floor ρ
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, hτ_lt, hτ_nonneg, hfloorτ'⟩
  have hfloorτ : Nat.floor τ = m := by
    simpa [m] using hfloorτ'
  have hgrowthτ :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    horder.exists_log_growth hτ hτ_nonneg
  rcases hadamard_factorization_of_growth (f := f) (ρ := τ) hτ_nonneg
      hentire hnot hgrowthτ with
    ⟨P, hdeg, hfac⟩
  refine ⟨P, ?_, ?_⟩
  · simpa [m, hfloorτ] using hdeg
  · intro z
    simpa [m, hfloorτ] using hfac z






end Complex.Hadamard

end
end

section
/-
Copied from PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
released under Apache 2.0 license as described in the file Vendor/PNT/LICENSE.
Modified for erdos-985: ported to Lean v4.36.0 / Mathlib fc4f59e5.
-/

/-!
# Polynomial derivatives and logarithmic derivatives

Auxiliary derivative identities for exponential polynomials, used in the polynomial factor
appearing in Hadamard products.
-/

@[expose] section

namespace Polynomial

/-- The logarithmic derivative of the exponential of a complex polynomial is the polynomial
derivative. -/
theorem logDeriv_exp_eval (P : ℂ[X]) (z : ℂ) :
    logDeriv (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z =
      Polynomial.eval z P.derivative := by
  have hderiv :
      deriv (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z =
        Complex.exp (Polynomial.eval z P) * Polynomial.eval z P.derivative := by
    simpa [Function.comp_def, mul_comm] using
      ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z (P.hasDerivAt z)).deriv
  rw [logDeriv_apply, hderiv]
  field_simp [Complex.exp_ne_zero (Polynomial.eval z P)]



end Polynomial

end

section



/-!
# Auxiliary lemmas for `hadamard_logDeriv`

* Passing from sums over the PNT+ multiplicity index `divisorZeroIndex₀ f univ` (each zero `ρ`
  repeated `analyticOrderNatAt f ρ` times) to multiplicity-weighted sums over `{ρ // f ρ = 0}`.
* The growth hypothesis `‖f z‖ ≤ C exp(C ‖z‖ log(‖z‖ + 2))` implies `EntireOfOrderAtMost 1 f`.
-/

namespace Erdos985.Analytic.HadamardAux

open Complex.Hadamard

variable {f : ℂ → ℂ}

lemma val_isZero (hf : Differentiable ℂ f) (p : divisorZeroIndex₀ f Set.univ) :
    f (divisorZeroIndex₀_val p) = 0 := by
  have h := divisorZeroIndex₀_val_mem_divisor_support p
  rw [divisor_univ_eq_analyticOrderNatAt_int hf] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by exact_mod_cast h)

/-- The zero underlying a multiplicity index. -/
noncomputable def zeroProj (hf : Differentiable ℂ f) (p : divisorZeroIndex₀ f Set.univ) :
    {ρ : ℂ // f ρ = 0} :=
  ⟨divisorZeroIndex₀_val p, val_isZero hf p⟩

/-- A sum over the multiplicity index is a multiplicity-weighted sum over the zero set. -/
lemma hasSum_weighted {E : Type*} [NormedAddCommGroup E]
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (g : ℂ → E) {a : E}
    (h : HasSum (fun p : divisorZeroIndex₀ f Set.univ => g (divisorZeroIndex₀_val p)) a) :
    HasSum (fun ρ : {ρ : ℂ // f ρ = 0} => analyticOrderNatAt f ρ • g ρ) a := by
  classical
  set π := zeroProj hf
  have h' := (Equiv.sigmaFiberEquiv π).hasSum_iff.mpr h
  refine h'.sigma fun ρ => ?_
  have hiff : ∀ p, π p = ρ ↔ p ∈ divisorZeroIndex₀_fiberFinset f (ρ : ℂ) := by
    intro p
    rw [mem_divisorZeroIndex₀_fiberFinset]
    simp [π, zeroProj, Subtype.ext_iff]
  let _ : Fintype {p // π p = ρ} :=
    Fintype.subtype (divisorZeroIndex₀_fiberFinset f (ρ : ℂ)) (fun p => (hiff p).symm)
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h0 => hf0 (by simpa [h0] using ρ.2)
  have hcard : Fintype.card {p // π p = ρ} = analyticOrderNatAt f ρ := by
    rw [← divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hf hρ0]
    exact Fintype.card_of_subtype _ (fun p => (hiff p).symm)
  have hc : ∀ c : {p // π p = ρ},
      g (divisorZeroIndex₀_val ((Equiv.sigmaFiberEquiv π) ⟨ρ, c⟩)) = g ρ := by
    intro c
    have : divisorZeroIndex₀_val c.1 = ρ := congrArg Subtype.val c.2
    simp [Equiv.sigmaFiberEquiv_apply, this]
  simp only [Function.comp_def, hc]
  rw [← hcard]
  convert hasSum_fintype (fun _ : {p // π p = ρ} => g ρ) using 1
  simp

/-- The order-one growth hypothesis gives finite order at most one in the PNT+ sense. -/
lemma entireOfOrderAtMost_one (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    EntireOfOrderAtMost 1 f := by
  obtain ⟨C, hC⟩ := hgrowth
  have hCpos : 0 < C := by
    have h0 := hC 0
    simp only [norm_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at h0
    exact lt_of_lt_of_le (norm_pos_iff.2 hf0) h0
  refine ⟨hf, fun ε hε => ?_⟩
  refine ⟨|Real.log C| + C * (1 + 1 / ε) + 1, by positivity, fun z => ?_⟩
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have h1 : 1 ≤ 1 + r := by linarith
  set Y := (1 + r) ^ ((1 : ℝ) + ε)
  have hA : 1 + r ≤ Y := Real.self_le_rpow_of_one_le h1 (by linarith)
  have hB : 1 ≤ Y := le_trans h1 hA
  have hlog : Real.log (r + 2) ≤ 1 + (1 + r) ^ ε / ε := by
    have h4 : Real.log (r + 2) ≤ Real.log 2 + Real.log (1 + r) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + r) hε
    linarith
  have hmul : (1 + r) * (1 + r) ^ ε = Y := by
    simp only [Y]
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have e1 : Real.log C ≤ |Real.log C| * Y :=
    le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hB)
  have e2 : C * r * Real.log (r + 2) ≤ C * (1 + 1 / ε) * Y := by
    calc C * r * Real.log (r + 2) ≤ C * (1 + r) * (1 + (1 + r) ^ ε / ε) := by
          gcongr
          · exact Real.log_nonneg (by linarith)
          · linarith
      _ = C * ((1 + r) + ((1 + r) * (1 + r) ^ ε) / ε) := by ring
      _ = C * ((1 + r) + Y / ε) := by rw [hmul]
      _ ≤ C * (Y + Y / ε) := by gcongr
      _ = C * (1 + 1 / ε) * Y := by ring
  calc ‖f z‖ ≤ C * Real.exp (C * r * Real.log (r + 2)) := hC z
    _ = Real.exp (Real.log C + C * r * Real.log (r + 2)) := by
      rw [Real.exp_add, Real.exp_log hCpos]
    _ ≤ Real.exp ((|Real.log C| + C * (1 + 1 / ε) + 1) * Y) := by
      gcongr
      have : (|Real.log C| + C * (1 + 1 / ε) + 1) * Y
          = |Real.log C| * Y + C * (1 + 1 / ε) * Y + Y := by ring
      rw [this]
      linarith

end Erdos985.Analytic.HadamardAux

end

section





/-!
# Hadamard factorization, logarithmic-derivative form, for entire functions of order ≤ 1

If `f` is entire, `f 0 ≠ 0`, and `‖f z‖ ≤ C exp(C ‖z‖ log(‖z‖ + 2))`, then the zeros `ρ`
(with multiplicity `m ρ`) satisfy `Σ m ρ / ‖ρ‖^(1+ε) < ∞` for every `ε > 0`, and
`f'/f (z) = b + Σ_ρ m ρ (1/(z - ρ) + 1/ρ)` away from the zeros.

The proof uses the general finite-order Hadamard factorization vendored from
PrimeNumberTheoremAnd (`Vendor/PNT`), whose zeros are indexed with multiplicity by
`Complex.Hadamard.divisorZeroIndex₀`; `Erdos985.Analytic.HadamardAux.hasSum_weighted`
converts those sums into multiplicity-weighted sums over `{ρ // f ρ = 0}`.
-/

namespace Erdos985.Analytic

open Complex.Hadamard HadamardAux

theorem hadamard_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    (∀ ε : ℝ, 0 < ε → Summable fun ρ : {ρ : ℂ // f ρ = 0} =>
        (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + ε)) ∧
    ∃ b : ℂ, ∀ z : ℂ, f z ≠ 0 →
      Summable (fun ρ : {ρ : ℂ // f ρ = 0} =>
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) ∧
      deriv f z / f z = b + ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) := by
  have hord := entireOfOrderAtMost_one hf hf0 hgrowth
  have hnot : ∃ z, f z ≠ 0 := ⟨0, hf0⟩
  have hsum2 : Summable (fun p : divisorZeroIndex₀ f Set.univ =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) := by
    simpa [Nat.floor_one] using hord.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hnot
  constructor
  · intro ε hε
    obtain ⟨C', hC', hlog⟩ :=
      hord.exists_log_growth (τ := 1 + ε / 2) (by linarith) (by linarith)
    have hs := summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (τ := 1 + ε)
      (by linarith) (by linarith) hf hnot ⟨C', hC', hlog⟩
    have hW := hasSum_weighted hf hf0 (fun x : ℂ => ‖x‖⁻¹ ^ (1 + ε)) hs.hasSum
    refine hW.summable.congr fun ρ => ?_
    simp [nsmul_eq_mul, Real.inv_rpow (norm_nonneg _), div_eq_mul_inv]
  · obtain ⟨P, hdeg, hfac⟩ :=
      hadamard_factorization_of_order (by norm_num : (0 : ℝ) ≤ 1) hnot hord
    refine ⟨P.coeff 1, fun z hz => ?_⟩
    have hz' : ∀ p : divisorZeroIndex₀ f Set.univ, z ≠ divisorZeroIndex₀_val p :=
      fun p h => hz (h ▸ val_isZero hf p)
    have hS := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum2 hz'
    have hW := hasSum_weighted hf hf0 (fun x : ℂ => 1 / (z - x) + 1 / x) hS.hasSum
    simp only [nsmul_eq_mul] at hW
    refine ⟨hW.summable, ?_⟩
    rw [hW.tsum_eq]
    have h0 : analyticOrderNatAt f 0 = 0 := by
      by_contra h
      exact hf0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    set G : ℂ → ℂ := divisorCanonicalProduct 1 f Set.univ with hG
    have hfun : f = fun w => Complex.exp (Polynomial.eval w P) * G w := by
      funext w
      simpa [h0, G, Nat.floor_one] using hfac w
    have hdiff_exp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z :=
      (P.differentiable.differentiableAt (x := z)).cexp
    have hG0 : G z ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne 1 f hsum2 hz'
    have hGd : DifferentiableAt ℂ G z := differentiableAt_divisorCanonicalProduct_univ 1 f hsum2 z
    have hP1 : Polynomial.eval z P.derivative = P.coeff 1 := by
      have hdeg' : P.degree ≤ 1 := by simpa [Nat.floor_one] using hdeg
      rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg']
      simp
    have hL : logDeriv f z = logDeriv ((fun w : ℂ => Complex.exp (Polynomial.eval w P)) * G) z := by
      conv_lhs => rw [hfun]
      rfl
    rw [← logDeriv_apply, hL, logDeriv_mul (f := fun w : ℂ => Complex.exp (Polynomial.eval w P)) (g := G) z
        (Complex.exp_ne_zero _) hG0 hdiff_exp hGd,
      Polynomial.logDeriv_exp_eval, hP1,
      logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hsum2 hz']

end Erdos985.Analytic

end

section


/-!
# The Cesàro–Perron kernel via Mellin inversion

The Mellin transform of `t ↦ max 0 (1 - t)` is `1 / (s (s + 1))` for `0 < re s`, and Mellin
inversion then evaluates `(1/2π) ∫ y^(c+ti) / ((c+ti)(c+ti+1)) dt = max 0 (1 - 1/y)`.
-/

open Complex MeasureTheory Set

namespace Erdos985.Analytic.PerronKernel

/-- The function whose Mellin transform is `1 / (s (s + 1))`. -/
noncomputable def cesaro (t : ℝ) : ℂ := ((max 0 (1 - t) : ℝ) : ℂ)

lemma continuous_cesaro : Continuous cesaro := by
  unfold cesaro; fun_prop

lemma cesaro_eq_on_Ioi {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    cesaro t = indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      - indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, cpow_one, max_eq_right (by linarith)]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp

lemma hasMellin_cesaro {s : ℂ} (hs : 0 < s.re) : HasMellin cesaro s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [cesaro_eq_on_Ioi ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [cesaro_eq_on_Ioi ht]

lemma denom_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
  have h0 : ((c : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero h0 h1

lemma norm_denom_ge (c : ℝ) (hc : 0 < c) (t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  have hs : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hs1 : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hn1 : ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs1
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2 := by
        rcases le_total (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)

lemma continuous_inv_denom (c : ℝ) (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  by
  have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact h0.mul (h0.add continuous_const)
  exact Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (denom_ne_zero c hc)

/-- The reciprocal of the denominator is integrable on the vertical line. -/
lemma integrable_inv_denom (c : ℝ) (hc : 0 < c) :
    Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (continuous_inv_denom c hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_one]
  have h := norm_denom_ge c hc t
  have hpos : 0 < min (c ^ 2) 1 * (1 + t ^ 2) := by positivity
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        one_div_le_one_div_of_le hpos h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, mul_inv]

theorem perron_cesaro_aux (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have hmel : ∀ t : ℝ, mellin cesaro ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_cesaro (s := (c : ℂ) + t * I) (by simpa using hc)).2
  have hconv : MellinConvergent cesaro (c : ℂ) := (hasMellin_cesaro (by simpa using hc)).1
  have hvert : VerticalIntegrable (mellin cesaro) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom c hc
  have hinv := mellinInv_mellin_eq (E := ℂ) c cesaro (x := 1 / y) (by positivity) hconv hvert
    continuous_cesaro.continuousAt
  have hint : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / y : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin cesaro ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y : ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  exact hinv

end Erdos985.Analytic.PerronKernel

end

section


/-!
# Perron's formula with the weight `(1 − n/N)`

`(1/2πi) ∫_{(c)} y^s / (s(s+1)) ds = max(0, 1 − 1/y)` for `y > 0`, `c > 0`, and the resulting
weighted Perron formula for an absolutely convergent Dirichlet series.
-/

open Complex MeasureTheory Set Filter

namespace Erdos985.Analytic.PerronKernel

theorem perron_kernel (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := perron_cesaro_aux y c hy hc
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [max_eq_right (by rw [sub_nonneg, div_le_one hy]; exact h1)]
  · rw [max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]

/-- The kernel `y^s / (s(s+1))` on the line `re s = c`. -/
noncomputable def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))

lemma norm_K (c y t : ℝ) (hy : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  unfold K
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp

lemma integrable_K (c y : ℝ) (hc : 0 < c) (hy : 0 < y) : Integrable (K c y) := by
  have hcont : Continuous (K c y) := by
    unfold K
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      h0.mul (h0.add continuous_const)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (y ^ c))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_K c y t hy]

lemma integral_norm_K (c y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  simp_rw [norm_K c y _ hy]
  rw [integral_const_mul]

lemma term_mul_eq (a : ℕ → ℂ) (c t : ℝ) (N n : ℕ) (hN : 1 ≤ N) :
    LSeries.term a ((c : ℂ) + t * I) n * ((N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * K c ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast,
      ofReal_natCast]
    field_simp

theorem perron_weighted (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
          / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  set C := ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hN0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * K c ((N : ℝ) / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (integrable_K c _ hc (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ c * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, integral_norm_K c _ (hpos n hn)]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left ((N : ℝ) ^ c * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) = fun t => ∑' n, G n t := by
    funext t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_eq a c t N n hN
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N : ℝ) / n then 1 - 1 / ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [perron_kernel _ c (hpos n hn) hc]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioo] at hn
    have hn0 : n ≠ 0 := by omega
    have hle : 1 ≤ (N : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact_mod_cast hn.2.le
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hnN : N ≤ n := by omega
      rcases eq_or_lt_of_le hnN with h | h
      · subst h
        have hNc : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0
        simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast hn0)]
      · have hlt : ¬ 1 ≤ (N : ℝ) / n := by
          rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast h
        simp [hlt]

end Erdos985.Analytic.PerronKernel

end

section


/-!
# Perron kernel with one extra simple pole, via Mellin inversion

For `w ≠ 0, -1` with `re w < c`, the function
`t ↦ t^(-w)/(w(w+1)) - 1/w + t/(1+w)` on `(0, 1]` (and `0` for `t > 1`) is continuous on
`(0, ∞)` and has Mellin transform `1/((s - w) s (s + 1))` on `re s = c`; Mellin inversion
at `1/x` then gives the residue formula.
-/

open Complex MeasureTheory Set Filter Topology

namespace Erdos985.Analytic.PerronKernel

/-- The expression on `(0, 1]`. -/
noncomputable def resExpr (w : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-w) / (w * (w + 1)) - 1 / w + (t : ℂ) / (1 + w)

/-- The function whose Mellin transform is `1/((s - w) s (s + 1))`. -/
noncomputable def resFun (w : ℂ) (t : ℝ) : ℂ := if t ≤ 1 then resExpr w t else 0

lemma resExpr_one (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ -1) : resExpr w 1 = 0 := by
  have h1 : w + 1 ≠ 0 := fun h => hw1 (eq_neg_of_add_eq_zero_left h)
  have h2 : 1 + w ≠ 0 := by rwa [add_comm]
  unfold resExpr
  simp only [ofReal_one, one_cpow]
  field_simp
  ring

lemma resFun_eq_on_Ioi (w : ℂ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    resFun w t = (1 / (w * (w + 1))) • indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (-w) : ℝ → ℂ) t
      - (1 / w) • indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      + (1 / (1 + w)) • indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold resFun resExpr
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    simp only [h1, ↓reduceIte]
    rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm, cpow_one]
    simp only [smul_eq_mul]
    ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    simp only [h1, ↓reduceIte]
    rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm]
    simp

lemma hasMellin_resFun {s w : ℂ} (hs : 0 < s.re) (hsw : w.re < s.re) (hw0 : w ≠ 0)
    (hw1 : w ≠ -1) : HasMellin (resFun w) s (1 / ((s - w) * s * (s + 1))) := by
  have hA := hasMellin_cpow_Ioc (-w) (s := s) (by simp; linarith)
  have hB := hasMellin_one_Ioc hs
  have hC := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hA' := hasMellin_const_smul hA.1 (1 / (w * (w + 1)))
  have hB' := hasMellin_const_smul hB.1 (1 / w)
  have hC' := hasMellin_const_smul hC.1 (1 / (1 + w))
  have hAB := hasMellin_sub hA'.1 hB'.1
  have h := hasMellin_add hAB.1 hC'.1
  rw [hAB.2, hA'.2, hB'.2, hC'.2, hA.2, hB.2, hC.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsw0 : s - w ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsw0' : s + -w ≠ 0 := by rwa [← sub_eq_add_neg]
  have h1 : w + 1 ≠ 0 := fun h => hw1 (eq_neg_of_add_eq_zero_left h)
  have h2 : 1 + w ≠ 0 := by rwa [add_comm]
  have hval : (1 / (w * (w + 1))) • (1 / (s + -w)) - (1 / w) • (1 / s)
      + (1 / (1 + w)) • (1 / (s + 1)) = 1 / ((s - w) * s * (s + 1)) := by
    simp only [smul_eq_mul, ← sub_eq_add_neg]
    field_simp
    ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [resFun_eq_on_Ioi w ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [resFun_eq_on_Ioi w ht]

lemma continuousAt_resFun (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ -1) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (resFun w) x₀ := by
  set a := min (x₀ / 2) (1 / 2) with ha
  have ha0 : 0 < a := lt_min (by positivity) (by norm_num)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hax : a < x₀ := (min_le_left _ _).trans_lt (by linarith)
  let g : ℝ → ℂ := fun t => if t ≤ 1 then resExpr w (max t a) else 0
  have hE : Continuous fun t : ℝ => resExpr w (max t a) := by
    have hm : Continuous fun t : ℝ => max t a := continuous_id.max continuous_const
    have hpow : Continuous fun t : ℝ => ((max t a : ℝ) : ℂ) ^ (-w) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      refine ContinuousAt.cpow (continuous_ofReal.comp hm).continuousAt continuousAt_const ?_
      exact ofReal_mem_slitPlane.2 (lt_of_lt_of_le ha0 (le_max_right _ _))
    unfold resExpr
    exact ((hpow.div_const _).sub continuous_const).add
      ((continuous_ofReal.comp hm).div_const _)
  have hg : Continuous g := by
    refine continuous_if_le continuous_id continuous_const hE.continuousOn
      continuous_const.continuousOn (fun t ht => ?_)
    rw [ht, max_eq_left ha1]
    exact resExpr_one w hw0 hw1
  have hev : g =ᶠ[𝓝 x₀] resFun w := by
    filter_upwards [Ioi_mem_nhds hax] with t ht
    simp only [g, resFun, max_eq_left (le_of_lt (mem_Ioi.1 ht))]
  exact hg.continuousAt.congr hev

lemma integrable_inv_denom_res (c : ℝ) (hc : 0 < c) (w : ℂ) (hw : w.re < c) :
    Integrable fun t : ℝ =>
      1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hδ : 0 < c - w.re := by linarith
  have hne : ∀ t : ℝ, ((c : ℂ) + t * I - w) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hcont : Continuous fun t : ℝ =>
      1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ =>
        ((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      ((h0.sub continuous_const).mul h0).mul (h0.add continuous_const)
    refine Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (fun t => ?_)
    rw [mul_assoc]
    exact mul_ne_zero (hne t) (denom_ne_zero c hc t)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (c - w.re)⁻¹)
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hge : c - w.re ≤ ‖(c : ℂ) + t * I - w‖ := by
    have := re_le_norm ((c : ℂ) + t * I - w); simpa using this
  rw [mul_assoc, norm_div, norm_div, norm_one, norm_mul]
  rw [← one_div_mul_one_div, ← one_div (c - w.re)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hδ hge)
    (one_div_nonneg.2 (norm_nonneg _))

theorem perron_residue_aux (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w.re < c)
    (hw0 : w ≠ 0) (hw1 : w ≠ -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (x : ℂ) ^ w / (w * (w + 1)) - 1 / w + (x : ℂ) ^ (-1 : ℂ) / (1 + w) := by
  have hx0 : 0 < x := by linarith
  have hmel : ∀ t : ℝ, mellin (resFun w) ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_resFun (s := (c : ℂ) + t * I) (by simpa using hc) (by simpa using hw) hw0 hw1).2
  have hconv : MellinConvergent (resFun w) (c : ℂ) :=
    (hasMellin_resFun (by simpa using hc) (by simpa using hw) hw0 hw1).1
  have hvert : VerticalIntegrable (mellin (resFun w)) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom_res c hc w hw
  have hinv := mellinInv_mellin_eq (E := ℂ) c (resFun w) (x := 1 / x) (by positivity) hconv hvert
    (continuousAt_resFun w hw0 hw1 (by positivity))
  have hint : (∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / x : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin (resFun w) ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (x : ℂ),
      inv_cpow_ofReal_nonneg hx0.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  rw [hinv]
  have hle : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  unfold resFun resExpr
  simp only [hle, ↓reduceIte]
  rw [ofReal_div, ofReal_one, one_div (x : ℂ), inv_cpow_ofReal_nonneg hx0.le, cpow_neg, inv_inv,
    cpow_neg_one]

end Erdos985.Analytic.PerronKernel

end

section


/-!
# Mellin-inversion helpers for the Perron kernels
-/

open Complex MeasureTheory Set Filter Topology

namespace Erdos985.Analytic.PerronAux

lemma inv_ofReal_cpow_neg {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]

/-- Mellin inversion, repackaged for vertical-line integrals `(1/2π) ∫ y^s F(s) dt`. -/
theorem perron_of_mellin {f : ℝ → ℂ} {F : ℂ → ℂ} {y c : ℝ} (hy : 0 < y)
    (hf : MellinConvergent f c) (hF : ∀ t : ℝ, mellin f (c + t * I) = F (c + t * I))
    (hFi : Integrable fun t : ℝ => F (c + t * I)) (hfc : ContinuousAt f y⁻¹) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * F (c + t * I)
      = f y⁻¹ := by
  have hV : VerticalIntegrable (mellin f) c := by
    unfold VerticalIntegrable
    simp_rw [hF]; exact hFi
  have := mellinInv_mellin_eq c f (inv_pos.2 hy) hf hV hfc
  rw [← this, mellinInv]
  simp_rw [hF, inv_ofReal_cpow_neg hy, smul_eq_mul]
  rw [Complex.real_smul]
  push_cast; ring

/-- Continuity of `indicator (Ioc 0 1) h` at a point `t > 0`, given that `h` vanishes at `1`
when `t = 1`. -/
lemma continuousAt_indicator_Ioc {h : ℝ → ℂ} {t : ℝ} (ht : 0 < t) (hh : ContinuousAt h t)
    (h1 : t = 1 → h 1 = 0) : ContinuousAt (indicator (Ioc 0 1) h) t := by
  rcases lt_trichotomy t 1 with h' | rfl | h'
  · refine hh.congr ?_
    filter_upwards [Ioo_mem_nhds ht h'] with u hu
    rw [indicator_of_mem (show u ∈ Ioc (0:ℝ) 1 from ⟨hu.1, hu.2.le⟩)]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (hh.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioc_mem_nhdsLE (show (0:ℝ) < 1 by norm_num)] with u hu
      rw [indicator_of_mem hu]
    · have : ContinuousWithinAt (fun _ : ℝ => (0 : ℂ)) (Ici 1) 1 := continuousWithinAt_const
      refine this.congr_of_eventuallyEq ?_ (by simp [h1 rfl])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rcases eq_or_lt_of_le (show (1:ℝ) ≤ u from hu) with rfl | hu'
      · simp [h1 rfl]
      · rw [indicator_of_notMem (fun hm : u ∈ Ioc (0:ℝ) 1 => absurd hm.2 (not_le.2 hu'))]
  · refine continuousAt_const.congr (f := fun _ => (0:ℂ)) ?_
    filter_upwards [Ioi_mem_nhds h'] with u hu
    rw [indicator_of_notMem (fun hm : u ∈ Ioc (0:ℝ) 1 => absurd hm.2 (not_le.2 (show 1 < u from hu)))]


/-- The basic Mellin pair `t^a 1_{(0,1]}` with explicit name. -/
noncomputable def P (a : ℂ) : ℝ → ℂ := indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ a)

lemma hasMellin_P (a : ℂ) {s : ℂ} (hs : 0 < s.re + a.re) : HasMellin (P a) s (1 / (s + a)) :=
  hasMellin_cpow_Ioc a hs

lemma hasMellin_three (α β γ a b d : ℂ) {s : ℂ} (ha : 0 < s.re + a.re) (hb : 0 < s.re + b.re)
    (hd : 0 < s.re + d.re) :
    HasMellin (indicator (Ioc 0 1) (fun t : ℝ => α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d)) s (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d))) := by
  have e : indicator (Ioc 0 1) (fun t : ℝ => α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) = fun t => (α • P a t + β • P b t) + γ • P d t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [P, ht]
  rw [e]
  have h1 := hasMellin_P a ha
  have h2 := hasMellin_P b hb
  have h3 := hasMellin_P d hd
  have k1 := hasMellin_const_smul h1.1 α
  have k2 := hasMellin_const_smul h2.1 β
  have k3 := hasMellin_const_smul h3.1 γ
  have k12 := hasMellin_add k1.1 k2.1
  have k := hasMellin_add k12.1 k3.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k12.2, k1.2, k2.2, k3.2, h1.2, h2.2, h3.2]
  simp [smul_eq_mul]

lemma integrableOn_P (a : ℂ) (ha : -1 < a.re) : IntegrableOn (P a) (Ioi 0) := by
  have := (hasMellin_P a (s := 1) (by simp; linarith)).1
  unfold MellinConvergent at this
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

lemma hasMellin_log_P (a : ℂ) {s : ℂ} (ha : -1 < a.re) (hs : 0 < s.re + a.re) :
    HasMellin (fun t : ℝ => (Real.log t : ℂ) * P a t) s (-1 / (s + a) ^ 2) := by
  have hloc : LocallyIntegrableOn (P a) (Ioi 0) := (integrableOn_P a ha).locallyIntegrableOn
  have htop : P a =O[atTop] (· ^ (-(s.re + 1))) := by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [P, indicator_of_notMem (fun hm : t ∈ Ioc (0:ℝ) 1 => absurd hm.2 (not_le.2 ht))]
  have hbot : P a =O[𝓝[>] 0] (· ^ (-(-a.re))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [P, indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩),
      norm_cpow_eq_rpow_re_of_pos ht.1, neg_neg, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  obtain ⟨hconv, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot
    (by linarith)
  have hne : s + a ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have hev : mellin (P a) =ᶠ[𝓝 s] fun z => (z + a)⁻¹ := by
    have hopen : IsOpen {z : ℂ | 0 < z.re + a.re} :=
      isOpen_lt continuous_const (continuous_re.add continuous_const)
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [(hasMellin_P a hz).2, one_div]
  have h2 : HasDerivAt (fun z => (z + a)⁻¹) (-1 / (s + a) ^ 2) s := by
    have := ((hasDerivAt_id s).add_const a).inv hne
    simp only [id] at this
    convert this using 1
  have h3 := (h2.congr_of_eventuallyEq hev).unique hder
  refine ⟨?_, ?_⟩
  · refine (hconv).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Complex.real_smul]
  · rw [h3]; unfold mellin; congr 1


/-- The general profile `1_{(0,1]}(t) (κ t^{a₀} log t + α t^a + β t^b + γ t^d)`. -/
noncomputable def prof (κ a₀ α β γ a b d : ℂ) : ℝ → ℂ :=
  indicator (Ioc 0 1) (fun t : ℝ => κ * ((Real.log t : ℂ) * (t : ℂ) ^ a₀) +
    (α * (t : ℂ) ^ a + β * (t : ℂ) ^ b + γ * (t : ℂ) ^ d))

lemma hasMellin_prof (κ a₀ α β γ a b d : ℂ) {s : ℂ} (ha₀ : -1 < a₀.re) (ha₀' : 0 < s.re + a₀.re)
    (ha : 0 < s.re + a.re) (hb : 0 < s.re + b.re) (hd : 0 < s.re + d.re) :
    HasMellin (prof κ a₀ α β γ a b d) s (κ * (-1 / (s + a₀) ^ 2) +
      (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d)))) := by
  have e : prof κ a₀ α β γ a b d = fun t => κ • ((Real.log t : ℂ) * P a₀ t) +
      indicator (Ioc 0 1) (fun t : ℝ => α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [prof, P, ht]
  rw [e]
  have h1 := hasMellin_log_P a₀ ha₀ ha₀'
  have k1 := hasMellin_const_smul h1.1 κ
  have h2 := hasMellin_three α β γ a b d ha hb hd
  have k := hasMellin_add k1.1 h2.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k1.2, h1.2, h2.2, smul_eq_mul]

lemma continuousAt_prof (κ a₀ α β γ a b d : ℂ) {t : ℝ} (ht : 0 < t)
    (h1 : t = 1 → α + β + γ = 0) : ContinuousAt (prof κ a₀ α β γ a b d) t := by
  refine continuousAt_indicator_Ioc ht ?_ (fun h => by simp [h1 h])
  have hc : ∀ e : ℂ, ContinuousAt (fun u : ℝ => (u : ℂ) ^ e) t :=
    fun e => continuousAt_ofReal_cpow_const t e (Or.inr ht.ne')
  have hl : ContinuousAt (fun u : ℝ => (Real.log u : ℂ)) t :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')
  exact (continuousAt_const.mul (hl.mul (hc a₀))).add
    (((continuousAt_const.mul (hc a)).add (continuousAt_const.mul (hc b))).add
      (continuousAt_const.mul (hc d)))

/-- Generic Perron evaluation via Mellin inversion. -/
theorem perron_prof {y c : ℝ} (hy : 0 < y) (κ a₀ α β γ a b d : ℂ)
    (ha₀ : -1 < a₀.re) (ha₀' : 0 < c + a₀.re) (ha : 0 < c + a.re) (hb : 0 < c + b.re)
    (hd : 0 < c + d.re) (h1 : y⁻¹ = 1 → α + β + γ = 0) {F : ℂ → ℂ}
    (hF : ∀ t : ℝ, κ * (-1 / ((c : ℂ) + t * I + a₀) ^ 2) +
      (α * (1 / ((c : ℂ) + t * I + a)) + β * (1 / ((c : ℂ) + t * I + b)) +
        γ * (1 / ((c : ℂ) + t * I + d))) = F (c + t * I))
    (hFi : Integrable fun t : ℝ => F (c + t * I)) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * F (c + t * I)
      = prof κ a₀ α β γ a b d y⁻¹ := by
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := by intro t; simp
  refine perron_of_mellin hy ?_ ?_ hFi (continuousAt_prof _ _ _ _ _ _ _ _ (inv_pos.2 hy) h1)
  · exact (hasMellin_prof κ a₀ α β γ a b d (s := (c : ℂ)) ha₀ (by simpa using ha₀')
      (by simpa using ha) (by simpa using hb) (by simpa using hd)).1
  · intro t
    rw [(hasMellin_prof κ a₀ α β γ a b d (s := (c : ℂ) + t * I) ha₀ (by rw [hre]; exact ha₀')
      (by rw [hre]; exact ha) (by rw [hre]; exact hb) (by rw [hre]; exact hd)).2, hF]

end Erdos985.Analytic.PerronAux

end

section


/-!
# Pointwise and integral bounds for the rational Perron kernels on `Re s = c`
-/

open Complex MeasureTheory Set Filter Topology

namespace Erdos985.Analytic.PerronAux

lemma norm_line_sq (c t : ℝ) : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, normSq_add_mul_I]

lemma line_add_one (c t : ℝ) : (c : ℂ) + t * I + 1 = ((c + 1 : ℝ) : ℂ) + t * I := by
  push_cast; ring

lemma abs_im_le_norm_line (c t : ℝ) : |t| ≤ ‖(c : ℂ) + t * I‖ := by
  simpa using abs_im_le_norm ((c : ℂ) + t * I)

lemma re_le_norm_sub (c t : ℝ) (w : ℂ) : c - w.re ≤ ‖(c : ℂ) + t * I - w‖ := by
  have := re_le_norm ((c : ℂ) + t * I - w)
  simpa using this

lemma abs_sub_im_le_norm_sub (c t : ℝ) (w : ℂ) : |t - w.im| ≤ ‖(c : ℂ) + t * I - w‖ := by
  have := abs_im_le_norm ((c : ℂ) + t * I - w)
  simpa using this

lemma c_le_norm_line {c : ℝ} (_hc : 0 ≤ c) (t : ℝ) : c ≤ ‖(c : ℂ) + t * I‖ := by
  have := re_le_norm ((c : ℂ) + t * I)
  simpa using this

lemma norm_line_le_add_one {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ := by
  rw [line_add_one]
  have h1 := norm_line_sq c t
  have h2 := norm_line_sq (c + 1) t
  have := norm_nonneg ((c : ℂ) + t * I)
  have := norm_nonneg (((c + 1 : ℝ) : ℂ) + t * I)
  nlinarith

lemma one_le_norm_line_add_one {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 1 ≤ ‖(c : ℂ) + t * I + 1‖ := by
  rw [line_add_one]; have := c_le_norm_line (c := c + 1) (by linarith) t; linarith

lemma min_mul_le_norm_line_sq (c t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ ^ 2 := by
  rw [norm_line_sq]
  have h1 : min (c ^ 2) 1 ≤ c ^ 2 := min_le_left _ _
  have h2 : min (c ^ 2) 1 ≤ 1 := min_le_right _ _
  nlinarith [sq_nonneg t]

lemma line_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith

lemma line_add_one_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I + 1 ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith

lemma line_sub_ne_zero {c : ℝ} (t : ℝ) {w : ℂ} (hw : w.re < c) : (c : ℂ) + t * I - w ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith

/-- Generic integrability for `G(t) / (s (s+1))` with `G` continuous and bounded. -/
lemma integrable_div_line_two {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) :
    Integrable fun t : ℝ => G t / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (integrable_inv_one_add_sq.const_mul (B / min (c ^ 2) 1)).mono' ?_ (ae_of_all _ ?_)
  · refine (hG.div (by fun_prop) fun t => ?_).aestronglyMeasurable
    exact mul_ne_zero (line_ne_zero hc t) (line_add_one_ne_zero hc t)
  · intro t
    rw [norm_div, norm_mul]
    have hs := min_mul_le_norm_line_sq c t
    have h1 := norm_line_le_add_one hc.le t
    have hpos : 0 < ‖(c : ℂ) + t * I‖ := norm_pos_iff.2 (line_ne_zero hc t)
    have hpos1 : 0 < ‖(c : ℂ) + t * I + 1‖ := norm_pos_iff.2 (line_add_one_ne_zero hc t)
    have key : min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc ‖G t‖ ≤ B := hB t
      _ = B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ * (min (c ^ 2) 1 * (1 + t ^ 2)) := by
          field_simp
      _ ≤ B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ *
          (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖) := by
          gcongr

/-- Generic integrability for `G(t) / ((s - w) s (s+1))` with `G` continuous and bounded. -/
lemma integrable_div_line_three {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) {w : ℂ} (hw : w.re < c) :
    Integrable fun t : ℝ =>
      G t / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hδ : 0 < c - w.re := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hG' : Continuous fun t : ℝ => G t / ((c : ℂ) + t * I - w) :=
    hG.div (by fun_prop) fun t => line_sub_ne_zero t hw
  have := integrable_div_line_two hc hG' (B := B / (c - w.re)) fun t => by
    rw [norm_div]
    exact div_le_div₀ hB0 (hB t) hδ (re_le_norm_sub c t w)
  refine this.congr (ae_of_all _ fun t => ?_)
  simp only
  rw [div_div, mul_assoc]


/-! ### Pointwise identities for the kernels with `x^s` -/

lemma norm_cpow_line {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    ‖(x : ℂ) ^ ((c : ℂ) + t * I)‖ = x ^ c := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp

lemma continuous_cpow_line {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Continuous fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 hx.ne'))


/-- Integrability of the Perron kernel `x^s/((s-w)s(s+1))` on `Re s = c`. -/
lemma integrable_perron_kernel {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {w : ℂ} (hw : w.re < c) :
    Integrable fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  integrable_div_line_three hc (continuous_cpow_line hx c) (B := x ^ c)
    (fun t => (norm_cpow_line hx c t).le) hw

/-- Integrability of the Cesàro kernel `x^s/(s(s+1))` on `Re s = c`. -/
lemma integrable_cesaro_kernel {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Integrable fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  integrable_div_line_two hc (continuous_cpow_line hx c) (B := x ^ c)
    (fun t => (norm_cpow_line hx c t).le)

/-! ### An integral bound explicit in `w` -/

/-- If `a + b ≥ D` then `1/(ab) ≤ (D/2)^{-θ} (a^{-(2-θ)} + b^{-(2-θ)})`. -/
lemma one_div_mul_le_rpow {a b D θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hab : D ≤ a + b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 / (a * b) ≤ (D / 2) ^ (-θ) * (a ^ (-(2 - θ)) + b ^ (-(2 - θ))) := by
  -- one-sided version, `a ≤ b`
  have key : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → D ≤ a + b →
      1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
    intro a b ha hb hle hab
    have hb2 : D / 2 ≤ b := by linarith
    have h1 : b ^ (-θ) ≤ (D / 2) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb2 (by linarith)
    have hp : (0 : ℝ) ≤ 1 - θ := by linarith
    have hap : a ^ (1 - θ) ≤ b ^ (1 - θ) := Real.rpow_le_rpow ha.le hle hp
    have hA : a ^ (-(2 - θ)) = (a * a ^ (1 - θ))⁻¹ := by
      rw [Real.rpow_neg ha.le, show 2 - θ = 1 + (1 - θ) by ring, Real.rpow_add ha, Real.rpow_one]
    have hB : b ^ (-θ) = b ^ (1 - θ) / b := by
      rw [Real.rpow_neg hb.le, show θ = 1 - (1 - θ) by ring, Real.rpow_sub hb, Real.rpow_one]
      field_simp
      rw [show 1 - (1 - (1 - θ)) = 1 - θ by ring]
    have hapos : 0 < a ^ (1 - θ) := Real.rpow_pos_of_pos ha _
    have hbpos : 0 < b ^ (1 - θ) := Real.rpow_pos_of_pos hb _
    calc 1 / (a * b) ≤ b ^ (-θ) * a ^ (-(2 - θ)) := by
          rw [hA, hB, div_le_iff₀ (by positivity)]
          field_simp
          exact hap
      _ ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
          gcongr
  have hA0 : 0 ≤ a ^ (-(2 - θ)) := Real.rpow_nonneg ha.le _
  have hB0 : 0 ≤ b ^ (-(2 - θ)) := Real.rpow_nonneg hb.le _
  have hD0 : 0 ≤ (D / 2) ^ (-θ) := Real.rpow_nonneg (by positivity) _
  rcases le_total a b with h | h
  · calc 1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := key a b ha hb h hab
      _ ≤ _ := by gcongr; linarith
  · calc 1 / (a * b) = 1 / (b * a) := by rw [mul_comm]
      _ ≤ (D / 2) ^ (-θ) * b ^ (-(2 - θ)) := key b a hb ha h (by linarith)
      _ ≤ _ := by gcongr; linarith


lemma norm_sub_lb {c δ : ℝ} (t : ℝ) {w : ℂ} (hw : w.re ≤ c - δ) :
    min δ 1 / 2 * (1 + |t - w.im|) ≤ ‖(c : ℂ) + t * I - w‖ := by
  have h1 := re_le_norm_sub c t w
  have h2 := abs_sub_im_le_norm_sub c t w
  have h3 : min δ 1 ≤ δ := min_le_left _ _
  have h4 : min δ 1 ≤ 1 := min_le_right _ _
  have h5 := abs_nonneg (t - w.im)
  nlinarith

lemma norm_add_one_lb {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    1 / 2 * (1 + |t|) ≤ ‖(c : ℂ) + t * I + 1‖ := by
  have h1 := one_le_norm_line_add_one hc t
  have h2 : |t| ≤ ‖(c : ℂ) + t * I + 1‖ := by
    rw [line_add_one]; exact abs_im_le_norm_line _ t
  linarith

lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) (v : ℝ) :
    Integrable fun t : ℝ => (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v

lemma integral_one_add_abs_rpow (r v : ℝ) :
    ∫ t : ℝ, (1 + |t - v|) ^ (-r) = ∫ t : ℝ, (1 + |t|) ^ (-r) :=
  integral_sub_right_eq_self (fun t : ℝ => (1 + |t|) ^ (-r)) v

/-- **Integral bound explicit in `w`.** For `Re w ≤ c - δ` and `0 ≤ θ < 1`,
`∫ |x^s / ((s - w)(s + 1))| dt ≤ K x^c (1 + |w|)^{-θ}` with `K = K(δ, θ)` independent of
`x`, `c` and `w`.  (Since `∫ dt/|s(s+1)| ≍ 1`, no bound better than `(1+|w|)^{-1}` is possible
here; summing over zeros `ρ` one uses the paired kernel
`x^s/(s(s+1)) (1/(s-ρ) + 1/ρ) = x^s/(ρ (s-ρ)(s+1))`, whose integral is then
`O(x^c |ρ|^{-1-θ})`.) -/
theorem integral_norm_kernel_two_le {δ θ : ℝ} (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x c : ℝ, 0 < x → 0 < c → ∀ w : ℂ, w.re ≤ c - δ →
      Integrable (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))) ∧
      ∫ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) := by
  set r : ℝ := 2 - θ with hr_def
  have hr : 1 < r := by rw [hr_def]; linarith
  set m : ℝ := min δ 1 / 2 with hm_def
  have hm : 0 < m := by rw [hm_def]; exact half_pos (lt_min hδ one_pos)
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-r) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  set A : ℝ := m ^ (-r) + (1 / 2 : ℝ) ^ (-r) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(6⁻¹ : ℝ) ^ (-θ) * A * J, by positivity, ?_⟩
  intro x c hx hc w hw
  have hwc : w.re < c := by linarith
  set D : ℝ := max 1 ‖w + 1‖ with hD_def
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  set C : ℝ := x ^ c * (D / 2) ^ (-θ) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the dominating function
  set h : ℝ → ℝ := fun t => C * (m ^ (-r) * (1 + |t - w.im|) ^ (-r) +
    (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r)) with hh
  have hint : Integrable h :=
    (((integrable_one_add_abs_rpow hr w.im).const_mul _).add
      ((integrable_one_add_abs_rpow hr 0).const_mul _)).const_mul _
  have hpt : ∀ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
      (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖ ≤ h t := by
    intro t
    set a := ‖(c : ℂ) + t * I - w‖
    set b := ‖(c : ℂ) + t * I + 1‖
    have ha : 0 < a := norm_pos_iff.2 (line_sub_ne_zero t hwc)
    have hb : 0 < b := norm_pos_iff.2 (line_add_one_ne_zero hc t)
    have hDab : D ≤ a + b := by
      refine max_le (by have := one_le_norm_line_add_one hc.le t; linarith) ?_
      have : w + 1 = ((c : ℂ) + t * I + 1) - ((c : ℂ) + t * I - w) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have hab := one_div_mul_le_rpow ha hb hD hDab hθ0 hθ1.le
    have hal : a ^ (-r) ≤ m ^ (-r) * (1 + |t - w.im|) ^ (-r) := by
      rw [← Real.mul_rpow hm.le (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_sub_lb t hw) (by linarith)
    have hbl : b ^ (-r) ≤ (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), sub_zero]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_add_one_lb hc.le t) (by linarith)
    rw [norm_div, norm_cpow_line hx, norm_mul, div_eq_mul_one_div]
    simp only [hh, hC]
    rw [mul_assoc]
    gcongr
    refine hab.trans ?_
    rw [hr_def] at hal hbl
    gcongr
  refine ⟨?_, ?_⟩
  · refine hint.mono' ?_ (ae_of_all _ hpt)
    exact ((continuous_cpow_line hx c).div (by fun_prop) fun t =>
      mul_ne_zero (line_sub_ne_zero t hwc) (line_add_one_ne_zero hc t)).aestronglyMeasurable
  · calc _ ≤ ∫ t, h t := integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) hint
          (ae_of_all _ hpt)
      _ = C * A * J := by
          simp only [hh]
          rw [integral_const_mul, integral_add ((integrable_one_add_abs_rpow hr w.im).const_mul _)
            ((integrable_one_add_abs_rpow hr 0).const_mul _), integral_const_mul,
            integral_const_mul, integral_one_add_abs_rpow, integral_one_add_abs_rpow]
          rw [hA]; ring
      _ ≤ _ := by
          rw [hC]
          have hw1 : (1 + ‖w‖) / 6 ≤ D / 2 := by
            have : ‖w‖ ≤ ‖w + 1‖ + 1 := by
              have := norm_sub_le (w + 1) 1; simpa using this
            have h1 : ‖w + 1‖ ≤ D := le_max_right _ _
            have h2 : (1 : ℝ) ≤ D := le_max_left _ _
            linarith
          have hθ' : (D / 2) ^ (-θ) ≤ (6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ) := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          calc x ^ c * (D / 2) ^ (-θ) * A * J
              ≤ x ^ c * ((6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ)) * A * J := by gcongr
            _ = _ := by ring


end Erdos985.Analytic.PerronAux

end

section





/-!
# Contour integrals of the weighted Perron kernel `x^s / (s (s + 1))`

All integrals are over the vertical line `Re s = c`, written `s = c + t i`, normalized by
`1/(2π)` (so they equal `(1/2πi) ∫_{(c)}`).

The proofs go through Mathlib's Mellin inversion theorem (`mellinInv_mellin_eq`): each rational
kernel is the Mellin transform of an explicit profile supported on `(0, 1]`
(see `Erdos985.Analytic.PerronAux.prof`), so no contour shifting is needed.
-/

open Complex MeasureTheory Set

namespace Erdos985.Analytic

open PerronAux

/-- Perron's formula for the Cesàro kernel: `(1/2πi)∫_{(c)} y^s/(s(s+1)) ds = max 0 (1 - 1/y)`. -/
theorem perron_cesaro (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) :=
  PerronKernel.perron_cesaro_aux y c hy hc

/-- Residue formula for one extra simple pole `w` left of the line, `x ≥ 1`. -/
theorem perron_residue (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w.re < c)
    (hw0 : w ≠ 0) (hw1 : w ≠ -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (x : ℂ) ^ w / (w * (w + 1)) - 1 / w + (x : ℂ) ^ (-1 : ℂ) / (1 + w) :=
  PerronKernel.perron_residue_aux x c hx hc w hw hw0 hw1

/-- Double-pole case `w = 0` of `perron_residue`: the residues of `x^s/(s^2(s+1))` at `0` and
`-1` sum to `log x - 1 + 1/x`. -/
theorem perron_residue_zero (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w = 0) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ) := by
  subst hw
  have hx0 : 0 < x := by linarith
  have key := perron_prof (c := c) hx0 (-1) 0 (-1) 0 1 0 0 1
    (by simp) (by simpa using hc) (by simpa using hc)
    (by simpa using hc) (by simpa using (show 0 < c + 1 by linarith))
    (fun _ => by ring) (F := fun s => 1 / ((s - 0) * s * (s + 1)))
    (fun t => by
      have h0 := line_ne_zero hc t
      have h1 := line_add_one_ne_zero hc t
      simp only [add_zero, sub_zero]
      field_simp
      ring)
    (integrable_div_line_three hc (G := fun _ => (1 : ℂ)) continuous_const (B := 1)
      (fun _ => by simp) (w := 0) (by simpa using hc))
  simp only [mul_one_div] at key
  rw [key, prof, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, Real.log_inv]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring

/-- Double-pole case `w = -1` of `perron_residue`: the residues of `x^s/(s(s+1)^2)` at `0` and
`-1` sum to `1 - 1/x - (log x)/x`. -/
theorem perron_residue_neg_one (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w = -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 1 - (x : ℂ) ^ (-1 : ℂ) - (x : ℂ) ^ (-1 : ℂ) * (Real.log x : ℂ) := by
  subst hw
  have hx0 : 0 < x := by linarith
  have key := perron_prof (c := c) hx0 1 1 1 (-1) 0 0 1 0
    (by simp) (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (fun _ => by ring) (F := fun s => 1 / ((s - -1) * s * (s + 1)))
    (fun t => by
      have h0 := line_ne_zero hc t
      have h1 := line_add_one_ne_zero hc t
      simp only [add_zero, sub_neg_eq_add]
      field_simp
      ring)
    (integrable_div_line_three hc (G := fun _ => (1 : ℂ)) continuous_const (B := 1)
      (fun _ => by simp) (w := -1) (by simp; linarith))
  simp only [mul_one_div] at key
  rw [key, prof, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, Real.log_inv]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring

/-! ### Integrability and bounds for dominated convergence over poles `w` -/

/-- The kernel of `perron_residue` is integrable on the line. -/
theorem perron_residue_integrable (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (w : ℂ) (hw : w.re < c) :
    Integrable fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  integrable_perron_kernel hx hc hw


/-- `∫ |x^s/((s-w)(s+1))| dt ≤ K x^c (1+|w|)^{-θ}` uniformly in `Re w ≤ c - δ`, any `θ < 1`.
Use with the paired Hadamard term `1/(s-ρ) + 1/ρ = s/(ρ(s-ρ))` to get summable
`O(x^c |ρ|^{-1-θ})` contributions. -/
theorem perron_pair_integral_norm_le {δ θ : ℝ} (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x c : ℝ, 0 < x → 0 < c → ∀ w : ℂ, w.re ≤ c - δ →
      Integrable (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))) ∧
      ∫ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) :=
  integral_norm_kernel_two_le hδ hθ0 hθ1


end Erdos985.Analytic

end

section


open Real Filter Topology

namespace Erdos985.Analytic.DigammaAux

/-- `log (1 + 1/n) ≤ (1/n + 1/(n+1))/2` (trapezoid bound for the convex function `1/x`). -/
lemma log_one_add_inv_le {a : ℝ} (ha : 0 < a) :
    log (1 + a⁻¹) ≤ 1 / (2 * a) + 1 / (2 * (a + 1)) := by
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have hle := hasSum_le (fun k : ℕ => ?_) (hasSum_log_one_add_inv ha) hg
  · refine hle.trans (le_of_eq ?_)
    have h2a : (2 * a + 1) ≠ 0 := by positivity
    have e1 : 1 - y ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
      rw [hy]; field_simp; ring
    rw [e1, hy]
    field_simp
    ring
  · rw [← hy, pow_succ, ← pow_mul]
    have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    have h2 : 0 ≤ y ^ (2 * k) * y := by positivity
    nlinarith

/-- The sequence `H_n - log n - 1/(2n)`, shifted to start at `n = 1`. -/
noncomputable def emSeq (m : ℕ) : ℝ :=
  (harmonic (m + 1) : ℝ) - log ((m + 1 : ℕ) : ℝ) - (1 / 2) / ((m + 1 : ℕ) : ℝ)

lemma emSeq_mono : Monotone emSeq := by
  refine monotone_nat_of_le_succ (fun m => ?_)
  have ha : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have key := log_one_add_inv_le ha
  have hlog : log (((m + 1 + 1 : ℕ) : ℝ)) = log ((m + 1 : ℕ) : ℝ) + log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) := by
    rw [← log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
    push_cast
    ring
  simp only [emSeq]
  rw [hlog, harmonic_succ (m + 1)]
  push_cast at key ⊢
  have : (1 : ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1 + 1)) = 
      ((m : ℝ) + 1 + 1)⁻¹ + 1 / 2 / (m + 1) - 1 / 2 / (m + 1 + 1) := by
    field_simp; ring
  linarith

lemma tendsto_emSeq : Tendsto emSeq atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - (1 / 2) / n) atTop
      (𝓝 (eulerMascheroniConstant - 0)) :=
    tendsto_harmonic_sub_log.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).mpr h1

lemma emSeq_le (m : ℕ) : emSeq m ≤ eulerMascheroniConstant :=
  emSeq_mono.ge_of_tendsto tendsto_emSeq m

lemma eulerMascheroniConstant_gt : (0.57688 : ℝ) < eulerMascheroniConstant := by
  refine lt_of_lt_of_le ?_ (emSeq_le 15)
  have hH : (harmonic 16 : ℝ) = 2436559 / 720720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hl : log ((16 : ℕ) : ℝ) = 4 * log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  simp only [emSeq]
  norm_num only [Nat.reduceAdd] at hH hl ⊢
  rw [hH, hl]
  linarith [log_two_lt_d9]

end Erdos985.Analytic.DigammaAux

end

section



/-!
# Digamma values used in Bach's zero-sum bound

Bach's bound evaluates `Re ψ((3/2 + a)/2)` for the parity `a ∈ {0, 1}` of the character,
that is, `ψ(3/4)` and `ψ(5/4)`. Exact values: `ψ(3/4) = π/2 − 3 log 2 − γ ≈ −1.08586` and
`ψ(5/4) = ψ(1/4) + 4 = 4 − π/2 − 3 log 2 − γ ≈ −0.22745`.
-/

namespace Erdos985.Analytic

open Complex





end Erdos985.Analytic

end

section



/-!
# Numerical bound for `∑ Λ(n) n^{-3/2}`

Strategy: with `S = ∑ Λ(n) n^{-3/2}`, `Z = ∑ n^{-3/2}` and `D = ∑ log n · n^{-3/2}`, the
Dirichlet convolution identity `Λ ⋆ 1 = log` gives `S · Z = D`. We bound `Z` from below and `D`
from above by the exact partial sums up to `n = 20` (with rational bounds on square roots and on
`log p` for primes `p ≤ 19`) plus elementary telescoping tail estimates:

* `n^{-3/2} ≥ 2/√n − 2/√(n+1)`;
* `log n · n^{-3/2} ≤ G(n−1) − G(n)` with `G(x) = (2 log x + 4)/√x` (mean value theorem and
  monotonicity of `log x / x^{3/2}` on `[2, ∞)`).

This yields `Z ≥ 2.6069`, `D ≤ 3.949`, hence `S ≤ 1.52` (the true value is `≈ 1.50523`).
-/

set_option linter.unusedSimpArgs false

open Real ArithmeticFunction

namespace Erdos985.Analytic.ConstantsAux


















lemma log_succ_le' (m : ℝ) (hm : 0 < m) :
    Real.log (m + 1) ≤ Real.log m + (1 / (2 * m) + 1 / (2 * (m + 1))) := by
  have h := Erdos985.Analytic.DigammaAux.log_one_add_inv_le hm
  have e : Real.log (m + 1) = Real.log m + Real.log (1 + m⁻¹) := by
    rw [← Real.log_mul hm.ne' (by positivity)]
    congr 1
    field_simp
  linarith



lemma log_primes_le :
    Real.log 2 ≤ 0.6931471808 ∧ Real.log 3 ≤ 1.098749 ∧ Real.log 5 ≤ 1.609512 ∧
    Real.log 7 ≤ 1.945980 ∧ Real.log 11 ≤ 2.398001 ∧ Real.log 13 ≤ 2.565052 ∧
    Real.log 17 ≤ 2.833350 ∧ Real.log 19 ≤ 2.944613 := by
  have p2 := Real.log_two_lt_d9.le
  have p3 : 2 * Real.log 3 ≤ 3 * Real.log 2 + (1 / (2 * 8) + 1 / (2 * (8 + 1))) := by
    have h := log_succ_le' 8 (by norm_num)
    have e1 : Real.log (8 + 1) = 2 * Real.log 3 := by
      rw [show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2^3 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p5 : 2 * Real.log 5 ≤ 3 * Real.log 2 + Real.log 3 + (1 / (2 * 24) + 1 / (2 * (24 + 1))) := by
    have h := log_succ_le' 24 (by norm_num)
    have e1 : Real.log (24 + 1) = 2 * Real.log 5 := by
      rw [show (24 : ℝ) + 1 = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
      rw [show (24 : ℝ) = 2^3 * 3 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p7 : 2 * Real.log 7 ≤ 4 * Real.log 2 + Real.log 3 + (1 / (2 * 48) + 1 / (2 * (48 + 1))) := by
    have h := log_succ_le' 48 (by norm_num)
    have e1 : Real.log (48 + 1) = 2 * Real.log 7 := by
      rw [show (48 : ℝ) + 1 = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
      rw [show (48 : ℝ) = 2^4 * 3 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p11 : 2 * Real.log 11 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 5 + (1 / (2 * 120) + 1 / (2 * (120 + 1))) := by
    have h := log_succ_le' 120 (by norm_num)
    have e1 : Real.log (120 + 1) = 2 * Real.log 11 := by
      rw [show (120 : ℝ) + 1 = 11 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (120 : ℝ) = 2^3 * 3 * 5 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p13 : 2 * Real.log 13 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 7 + (1 / (2 * 168) + 1 / (2 * (168 + 1))) := by
    have h := log_succ_le' 168 (by norm_num)
    have e1 : Real.log (168 + 1) = 2 * Real.log 13 := by
      rw [show (168 : ℝ) + 1 = 13 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 168 = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
      rw [show (168 : ℝ) = 2^3 * 3 * 7 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p17 : 2 * Real.log 17 ≤ 5 * Real.log 2 + 2 * Real.log 3 + (1 / (2 * 288) + 1 / (2 * (288 + 1))) := by
    have h := log_succ_le' 288 (by norm_num)
    have e1 : Real.log (288 + 1) = 2 * Real.log 17 := by
      rw [show (288 : ℝ) + 1 = 17 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 288 = 5 * Real.log 2 + 2 * Real.log 3 := by
      rw [show (288 : ℝ) = 2^5 * 3^2 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p19 : 2 * Real.log 19 ≤ 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + (1 / (2 * 360) + 1 / (2 * (360 + 1))) := by
    have h := log_succ_le' 360 (by norm_num)
    have e1 : Real.log (360 + 1) = 2 * Real.log 19 := by
      rw [show (360 : ℝ) + 1 = 19 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (360 : ℝ) = 2^3 * 3^2 * 5 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  norm_num at *
  refine ⟨p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith


end Erdos985.Analytic.ConstantsAux

end

section




/-!
# Explicit numerical constants: digamma values and `-ζ'/ζ(3/2)`

True values: `ψ(3/4) ≈ -1.0858609`, `ψ(5/4) ≈ -0.2274535`, `Σ Λ(n) n^{-3/2} ≈ 1.5052`.

The digamma bounds come from the closed forms in `Erdos985.Analytic.Digamma`; the von Mangoldt
bound is proved in `Erdos985.Analytic.Constants.VonMangoldt`.
-/

open Complex ArithmeticFunction

namespace Erdos985.Analytic







end Erdos985.Analytic

end

section








/-!
# Bach's non-principal bound from Hadamard and Perron  (assembly)

Notation: `χ` is primitive and non-trivial mod `N`, and `Λ(s) = completedLFunction χ s`, using
Mathlib's normalisation (`= gammaFactor χ s · L(s,χ)`, with no conductor factor). Write
`D = Λ'/Λ`, `a ∈ {0, 1}` for the parity of `χ`, `G(s) = -½ log π + ½ ψ((s+a)/2)` for the
logarithmic derivative of the gamma factor, and `K(s) = x^s / (s(s+1))`.

1. Perron (`PerronKernel.perron_weighted`, `c = 2`): `bachSum χ x = (1/2π) ∫ (−L'/L)(2+it) K dt`.
2. `−L'/L = −(D − D(2)) + (G − G(2)) − L'/L(2)`, and `(1/2π) ∫ K = 1 − 1/x`.
3. Hadamard: `D(s) − D(2) = Σ_ρ m_ρ (1/(s−ρ) − 1/(2−ρ))`. The constant `b` cancels.
4. Integrating term by term with `perron_residue_aux` (`w = ρ`) gives `explicit_formula`.
5. Under GRH (`ρ = ½ + iγ`, so `|ρ(2−ρ)| = |ρ(ρ+1)|` and `|(2−ρ)(1+ρ)| ≥ |ρ(ρ+1)|`):
   - `‖zeroTerm x ρ‖ ≤ (√x + 2 + 3/x) / ‖ρ(ρ+1)‖`;
   - `‖gammaPart‖ ≤ log x + 1`;
   - `‖L'/L(2)‖ ≤ Σ Λ(n)/n² ≤ 0.6`;
   - `Σ_ρ m_ρ/‖ρ(ρ+1)‖ ≤ (2/3)(log N + 5/3)`. This last one comes from
     `Re Σ_ρ 1/(s−ρ) = ½ log N + Re D(s)` at `s = 3/2`, which uses Hadamard at `s = 1` and the
     functional equation. Then `1/|ρ(ρ+1)| ≤ (4/3)/(1+γ²) = (4/3) Re 1/(3/2 − ρ)`.
6. Together these give exactly MTT Lemma 1, the statement of `Erdos985.bach_nonprincipal`.
-/

namespace Erdos985.Analytic

open Complex ArithmeticFunction MeasureTheory
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- Parity of a Dirichlet character: `0` if even, `1` if odd. -/
noncomputable def parity (χ : DirichletCharacter ℂ N) : ℕ := if χ.Even then 0 else 1

/-- Logarithmic derivative of Mathlib's `gammaFactor χ`: `-½ log π + ½ ψ((s+a)/2)`. -/
noncomputable def gammaLogDeriv (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma ((s + parity χ) / 2)

/-- The gamma-factor contribution to the weighted explicit formula. -/
noncomputable def gammaPart (χ : DirichletCharacter ℂ N) (x : ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
    (gammaLogDeriv χ (2 + t * I) - gammaLogDeriv χ 2) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))

/-- The contribution of one zero `ρ`, before multiplicity. -/
noncomputable def zeroTerm (x : ℕ) (ρ : ℂ) : ℂ :=
  (1 - 1 / (x : ℂ)) / (2 - ρ)
    - ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ))

end Erdos985.Analytic

end

section


/-!
# Derivative of the archimedean gamma factor
-/

namespace Erdos985.Analytic.StepAAux

open Complex

theorem hasDerivAt_Gamma_digamma {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt Gamma (Gamma w * digamma w) w := by
  have hd : DifferentiableAt ℂ Gamma w := differentiableAt_Gamma w fun m h => by
    rw [h] at hw; simp at hw; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  convert hd.hasDerivAt using 1
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos hw)]

theorem hasDerivAt_Gammaℝ {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt Gammaℝ (Gammaℝ w * (-(1 / 2) * (Real.log Real.pi : ℂ)
      + (1 / 2) * digamma (w / 2))) w := by
  have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) w := by
    simpa using ((hasDerivAt_id w).neg.div_const 2)
  have h2 := h1.const_cpow (c := (Real.pi : ℂ)) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h3 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) w := by
    simpa using (hasDerivAt_id w).div_const 2
  have hw2 : 0 < (w / 2).re := by simp; linarith
  have h4 := (hasDerivAt_Gamma_digamma hw2).comp w h3
  have h5 := h2.mul h4
  have hlog : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (ofReal_log Real.pi_pos.le).symm
  convert h5 using 1
  · rfl
  · rw [hlog, Gammaℝ_def]; simp only [Function.comp_apply]; ring

variable {N : ℕ}

theorem hasDerivAt_gammaFactor (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (DirichletCharacter.gammaFactor χ)
      (DirichletCharacter.gammaFactor χ s * gammaLogDeriv χ s) s := by
  classical
  by_cases he : χ.Even
  · have hfun : DirichletCharacter.gammaFactor χ = Gammaℝ := funext he.gammaFactor_def
    rw [hfun]
    convert hasDerivAt_Gammaℝ hs using 2
    simp [gammaLogDeriv, parity, he]
  · have hfun : DirichletCharacter.gammaFactor χ = fun z => Gammaℝ (z + 1) := by
      funext z; simp [DirichletCharacter.gammaFactor, he]
    rw [hfun]
    have h := (hasDerivAt_Gammaℝ (w := s + 1) (by simp; linarith)).comp s
      ((hasDerivAt_id s).add_const 1)
    convert h using 1
    · rfl
    · simp [gammaLogDeriv, parity, he]

theorem gammaFactor_ne_zero (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  classical
  by_cases he : χ.Even
  · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · simp only [DirichletCharacter.gammaFactor, he, ite_false]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

end Erdos985.Analytic.StepAAux

end

section


namespace Erdos985.Analytic

open Complex ArithmeticFunction MeasureTheory
open scoped Classical

variable {N : ℕ} [NeZero N]

/-! ### Step A: zeros, log-derivatives -/

/-- A zero of `Λ(·, χ)` at `1 - s` is a zero of `Λ(·, χ⁻¹)` at `s`. -/
theorem completedLFunction_inv_eq_zero {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive)
    {s : ℂ} (hs : DirichletCharacter.completedLFunction χ (1 - s) = 0) :
    DirichletCharacter.completedLFunction χ⁻¹ s = 0 := by
  rw [hprim.completedLFunction_one_sub] at hs
  rcases mul_eq_zero.mp hs with h | h
  · exfalso
    rcases mul_eq_zero.mp h with h | h
    · rw [cpow_eq_zero_iff] at h
      exact NeZero.ne N (by exact_mod_cast h.1)
    · exact DirichletCharacter.rootNumber_ne_zero hprim h
  · exact h


/-- At a zero of `Λ` (away from `s = 0`) the L-function vanishes. -/
theorem LFunction_eq_zero_of_completed {χ : DirichletCharacter ℂ N} {s : ℂ} (hs : s ≠ 0)
    (h : DirichletCharacter.completedLFunction χ s = 0) : DirichletCharacter.LFunction χ s = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs), h, zero_div]

/-- Under GRH every zero of the completed L-function lies on `Re s = 1/2`. -/
theorem completedLFunction_zero_re (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : DirichletCharacter.completedLFunction χ ρ = 0) : ρ.re = 1 / 2 := by
  rcases lt_trichotomy ρ.re (1 / 2) with h | h | h
  · exfalso
    have h1 : DirichletCharacter.completedLFunction χ (1 - (1 - ρ)) = 0 := by simpa using hρ
    have h2 := completedLFunction_inv_eq_zero hprim h1
    have hne : (1 - ρ) ≠ 0 := fun h' => by
      have := congrArg Complex.re h'; simp at this; linarith
    exact hGRH N χ⁻¹ (1 - ρ) (by simp; linarith) (Or.inl (by simpa using hχ))
      (LFunction_eq_zero_of_completed hne h2)
  · exact h
  · exfalso
    have hne : ρ ≠ 0 := fun h' => by rw [h'] at h; simp at h; linarith
    exact hGRH N χ ρ h (Or.inl hχ) (LFunction_eq_zero_of_completed hne hρ)

/-- `L'/L = Λ'/Λ − G` to the right of `Re s = 1`. -/
theorem logDeriv_LFunction_eq {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = deriv (DirichletCharacter.completedLFunction χ) s
          / DirichletCharacter.completedLFunction χ s - gammaLogDeriv χ s := by
  have hs0 : 0 < s.re := by linarith
  have hL : DirichletCharacter.LFunction χ s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
  have hγ := StepAAux.gammaFactor_ne_zero χ hs0
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[nhds s]
      fun w => DirichletCharacter.gammaFactor χ w * DirichletCharacter.LFunction χ w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show s ∈ {w : ℂ | 0 < w.re} from hs0)] with w hw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w
      (Or.inl fun h => by rw [h] at hw; simp at hw),
      mul_div_cancel₀ _ (StepAAux.gammaFactor_ne_zero χ hw)]
  have hd : HasDerivAt (fun w => DirichletCharacter.gammaFactor χ w * DirichletCharacter.LFunction χ w) _ s :=
    (StepAAux.hasDerivAt_gammaFactor χ hs0).mul
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ)).hasDerivAt
  rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds]
  field_simp
  ring

end Erdos985.Analytic

end

section


/-!
# A growth class `‖F s‖ ≤ K exp(a (‖s‖ + b) log (‖s‖ + b))`

Auxiliary for `Erdos985.Analytic.XiOrder`: closure properties of this class and the fact that it
implies the bound `‖F z‖ ≤ C exp(‖z‖ ^ (1 + ε))` for every `ε > 0`.
-/

namespace Erdos985.Analytic.XiOrderAux

open Real

/-- `F` grows at most like `exp(a (‖s‖ + b) log (‖s‖ + b))`. -/
def LogGrowth (F : ℂ → ℂ) : Prop :=
  ∃ K a b : ℝ, 0 ≤ a ∧ 3 ≤ b ∧ ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))

lemma one_le_log_of_three_le {u : ℝ} (hu : 3 ≤ u) : 1 ≤ log u := by
  have h3 : exp 1 < 3 := lt_of_lt_of_le exp_one_lt_d9 (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  linarith

lemma ulogu_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : u * log u ≤ v * log v :=
  mul_le_mul huv (log_le_log (by linarith) huv) (log_nonneg hu) (by linarith)

lemma expo_mono {a a' b b' y y' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 3 ≤ b) (hy : 0 ≤ y)
    (hle : y + b ≤ y' + b') :
    a * ((y + b) * log (y + b)) ≤ a' * ((y' + b') * log (y' + b')) := by
  have h1 : 1 ≤ log (y + b) := one_le_log_of_three_le (by linarith)
  have h2 : (y + b) * log (y + b) ≤ (y' + b') * log (y' + b') :=
    ulogu_mono (by linarith) hle
  have h3 : 0 ≤ (y' + b') * log (y' + b') := by nlinarith
  exact mul_le_mul haa h2 (by nlinarith) (ha.trans haa)

lemma LogGrowth.nonneg_K {F : ℂ → ℂ} {K a b : ℝ}
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (exp_pos _)

lemma LogGrowth.mono {F : ℂ → ℂ} {K a b : ℝ} (ha : 0 ≤ a) (hb : 3 ≤ b)
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) {a' b' : ℝ} (haa : a ≤ a')
    (hbb : b ≤ b') : ∀ s, ‖F s‖ ≤ K * exp (a' * ((‖s‖ + b') * log (‖s‖ + b'))) := by
  intro s
  refine (h s).trans (mul_le_mul_of_nonneg_left ?_ (LogGrowth.nonneg_K h))
  exact exp_le_exp.2 (expo_mono ha haa hb (norm_nonneg _) (by linarith))

lemma LogGrowth.congr {F G : ℂ → ℂ} (hF : LogGrowth F) (h : ∀ s, F s = G s) : LogGrowth G := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  exact ⟨K, a, b, ha, hb, fun s => h s ▸ hK s⟩

lemma LogGrowth.const (c : ℂ) : LogGrowth (fun _ => c) :=
  ⟨‖c‖, 0, 3, le_rfl, le_rfl, fun s => by simp⟩

lemma LogGrowth.add {F G : ℂ → ℂ} (hF : LogGrowth F) (hG : LogGrowth G) :
    LogGrowth (fun s => F s + G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K + K', max a a', max b b', le_max_of_le_left ha, le_max_of_le_left hb, fun s => ?_⟩
  have h1 := LogGrowth.mono ha hb hK (le_max_left a a') (le_max_left b b') s
  have h2 := LogGrowth.mono ha' hb' hK' (le_max_right a a') (le_max_right b b') s
  calc ‖F s + G s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

lemma LogGrowth.mul {F G : ℂ → ℂ} (hF : LogGrowth F) (hG : LogGrowth G) :
    LogGrowth (fun s => F s * G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K * K', a + a', max b b', add_nonneg ha ha', le_max_of_le_left hb, fun s => ?_⟩
  have h1 := LogGrowth.mono ha hb hK le_rfl (le_max_left b b') s
  have h2 := LogGrowth.mono ha' hb' hK' le_rfl (le_max_right b b') s
  rw [norm_mul]
  calc ‖F s‖ * ‖G s‖ ≤ _ := mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (LogGrowth.nonneg_K hK) (exp_pos _).le)
    _ = _ := by rw [add_mul a a', exp_add]; ring

lemma LogGrowth.sum {ι : Type*} (S : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ S, LogGrowth (F i)) : LogGrowth (fun s => ∑ i ∈ S, F i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (LogGrowth.const 0).congr (fun s => by simp)
  | insert i S hi ih =>
    refine ((hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))).congr (fun s => ?_)
    rw [Finset.sum_insert hi]

lemma LogGrowth.comp {F : ℂ → ℂ} (hF : LogGrowth F) {g : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ s, ‖g s‖ ≤ ‖s‖ + d) : LogGrowth (fun s => F (g s)) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  refine ⟨K, a, b + d, ha, by linarith, fun s => (hK (g s)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (LogGrowth.nonneg_K hK)
  exact expo_mono ha le_rfl hb (norm_nonneg _) (by linarith [hg s])

lemma LogGrowth.natCast_cpow_neg {N : ℕ} (hN : 0 < N) : LogGrowth (fun s => (N : ℂ) ^ (-s)) := by
  refine ⟨1, log N, 3, log_natCast_nonneg N, le_rfl, fun s => ?_⟩
  rw [Complex.norm_natCast_cpow_of_pos hN, one_mul]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ log (N : ℝ) := log_nonneg hN1
  calc (N : ℝ) ^ (-s).re ≤ (N : ℝ) ^ ‖s‖ :=
        rpow_le_rpow_of_exponent_le hN1 (by
          rw [Complex.neg_re]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm s))
    _ = exp (log N * ‖s‖) := by
        rw [rpow_def_of_pos (by exact_mod_cast hN)]
    _ ≤ _ := by
        refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hlog)
        have h1 : 1 ≤ log (‖s‖ + 3) := one_le_log_of_three_le (by linarith [norm_nonneg s])
        nlinarith [norm_nonneg s]



end Erdos985.Analytic.XiOrderAux

end

section


/-!
# Growth of `WeakFEPair.Λ₀` for kernels with exponential decay

If the kernels `f - f₀` and `g - g₀` of a weak FE-pair decay like `C exp(-p t)` for `t > 1`, then
`Λ₀ = mellin f_modif` satisfies `‖Λ₀ s‖ ≤ exp(O(‖s‖ log ‖s‖))`.
-/

namespace Erdos985.Analytic.XiOrderAux

open Real Set MeasureTheory
open scoped Nat

lemma exp_neg_le_factorial_mul {y : ℝ} (hy : 0 < y) (m : ℕ) : exp (-y) ≤ m ! * y⁻¹ ^ m := by
  have h := pow_div_factorial_le_exp (x := y) (hx := hy.le) (n := m)
  have hpos : 0 < y ^ m / m ! := by positivity
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (y ^ m / m !)⁻¹ := inv_anti₀ hpos h
    _ = m ! * y⁻¹ ^ m := by rw [inv_div, inv_pow, div_eq_mul_inv]

/-- The dominating function. -/
noncomputable def domFun : ℝ → ℝ :=
  (Ioc 0 1).indicator (fun _ => (1 : ℝ)) + (Ioi 1).indicator (fun t => t ^ (-2 : ℝ))

lemma integrableOn_domFun : IntegrableOn domFun (Ioi 0) := by
  have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (h1.add h2).integrableOn

/-- Pointwise bound on the Mellin integrand. -/
lemma integrand_bound (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * domFun t := by
  have hsre : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
  have hk := P.hk
  have hA : 0 ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by positivity
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · -- `0 < t < 1`: use the functional equation
    have hdom : domFun t = 1 := by
      simp [domFun, indicator, ht, h1.le, not_lt.2 h1.le]
    rw [hdom, mul_one]
    have hfm : P.f_modif t = (P.ε * ((1 / t) ^ P.k : ℝ)) • (P.g (1 / t) - P.g₀) := by
      have hfe := P.h_feq (1 / t) (by simpa using ht)
      rw [one_div_one_div] at hfe
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator, mem_Ioi, mem_Ioo, ht, h1,
        and_self, ite_true, not_lt.2 h1.le, ite_false, zero_add, hfe, smul_sub]
      congr 2
      rw [one_div, inv_rpow ht.le, rpow_neg ht.le]
    have h1t : 1 < 1 / t := by rw [lt_one_div one_pos ht, div_one]; exact h1
    rw [hfm, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hgb := hg (1 / t) h1t
    have he := exp_neg_le_factorial_mul (show 0 < p * (1 / t) by positivity) m
    rw [neg_mul] at hgb
    have hcalc : t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m) ≤ 1 := by
      rw [one_div, inv_inv, inv_rpow ht.le, ← rpow_neg ht.le, ← rpow_natCast,
        ← rpow_add ht, ← rpow_add ht]
      apply rpow_le_one ht.le h1.le
      have := neg_abs_le s.re
      linarith
    calc t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * (C * (m ! * (p * (1 / t))⁻¹ ^ m))) := by
          gcongr
          exact hgb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * ‖P.ε‖ * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m)) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * ‖P.ε‖ * m ! * p⁻¹ ^ m * 1 := by gcongr
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by
          rw [mul_one]; gcongr; exact le_max_right _ _
  · have h0 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg hA (by simp [domFun])
  · -- `t > 1`
    have hdom : domFun t = t ^ (-2 : ℝ) := by
      simp [domFun, indicator, h1, not_le.2 h1]
    rw [hdom]
    have hfm : P.f_modif t = P.f t - P.f₀ := by
      simp [WeakFEPair.f_modif, indicator, h1, not_lt.2 h1.le]
    rw [hfm]
    have he := exp_neg_le_factorial_mul (show 0 < p * t by positivity) m
    have hfb := hf t h1
    rw [neg_mul] at hfb
    have ht0 : 0 < t := ht
    have hcalc : t ^ (s.re - 1) * t⁻¹ ^ m ≤ t ^ (-2 : ℝ) := by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg ht.le, ← rpow_add ht]
      apply rpow_le_rpow_of_exponent_le h1.le
      have := le_abs_self s.re
      linarith
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖
        ≤ t ^ (s.re - 1) * (C * (m ! * (p * t)⁻¹ ^ m)) := by
          gcongr
          exact hfb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * 1 * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * t⁻¹ ^ m) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * t ^ (-2 : ℝ) := by
          gcongr
          exact le_max_left _ _

lemma Λ₀_bound (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) :
    ‖P.Λ₀ s‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * ∫ t in Ioi 0, domFun t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrableOn_domFun.const_mul _) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t ht => integrand_bound P hp hC hf hg s m hm t ht)

/-- `Λ₀` of a weak FE-pair with exponentially decaying kernels lies in the growth class. -/
theorem Λ₀_logGrowth (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t)) : LogGrowth P.Λ₀ := by
  set I0 := ∫ t in Ioi 0, domFun t
  set Q := max 1 p⁻¹
  have hQ : 1 ≤ Q := le_max_left _ _
  have hk := P.hk
  set b := P.k + 5
  refine ⟨C * max 1 ‖P.ε‖ * I0, 1 + log Q, b, by linarith [log_nonneg hQ], by linarith,
    fun s => ?_⟩
  set m := ⌈‖s‖ + P.k + 1⌉₊
  have hm : ‖s‖ + P.k + 1 ≤ m := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ ‖s‖ + b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ‖s‖ + P.k + 1 by positivity)
    linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith [norm_nonneg s]
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi (fun t _ => by
    simp only [domFun, Pi.add_apply]
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun t ht => rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _) _))
  refine (Λ₀_bound P hp hC hf hg s m hm).trans ?_
  -- `m! p⁻¹^m ≤ (m Q)^m = exp (m log (m Q))`
  have hfac : (m ! : ℝ) * p⁻¹ ^ m ≤ exp ((1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b))) := by
    have h1 : (m ! : ℝ) * p⁻¹ ^ m ≤ ((m : ℝ) * Q) ^ m := by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact le_max_right _ _
    have h2 : ((m : ℝ) * Q) ^ m = exp (m * log (m * Q)) := by
      rw [← log_pow, exp_log (by positivity)]
    have hL : 1 ≤ log (‖s‖ + b) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have hlogQ : 0 ≤ log Q := log_nonneg hQ
    have h3 : (m : ℝ) * log (m * Q) ≤ (1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b)) := by
      rw [log_mul (by positivity) (by positivity)]
      have e1 : (m : ℝ) * log m ≤ (‖s‖ + b) * log (‖s‖ + b) := ulogu_mono hm1 hm'
      have e2 : (m : ℝ) * log Q ≤ (‖s‖ + b) * log (‖s‖ + b) * log Q := by
        have : (m : ℝ) ≤ (‖s‖ + b) * log (‖s‖ + b) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hlogQ
      nlinarith
    rw [h2] at h1
    exact h1.trans (exp_le_exp.2 h3)
  have hE : 0 ≤ C * max 1 ‖P.ε‖ := by positivity
  calc C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * I0 = C * max 1 ‖P.ε‖ * I0 * (m ! * p⁻¹ ^ m) := by ring
    _ ≤ _ := by gcongr

end Erdos985.Analytic.XiOrderAux

end

section


/-!
# Growth of the completed Dirichlet L-function

For a non-trivial Dirichlet character `χ`, `completedLFunction χ` lies in the class `LogGrowth`.
-/

namespace Erdos985.Analytic.XiOrderAux

open Real Set Filter Asymptotics HurwitzZeta

lemma exp_bound_of_isBigO {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) {p : ℝ} (hp : 0 ≤ p)
    (h : F =O[atTop] fun x => exp (-p * x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 1 < t → |F t| ≤ C * exp (-p * t) := by
  obtain ⟨c, hc'⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hc'
  set T' := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T')).exists_bound_of_continuousOn
    (hc.mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0 * exp (p * T')), by positivity, fun t ht => ?_⟩
  rcases le_total T' t with h1 | h1
  · have := hT t ((le_max_left _ _).trans h1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h2 := hM t ⟨ht.le, h1⟩
    rw [Real.norm_eq_abs] at h2
    calc |F t| ≤ max M 0 := h2.trans (le_max_left _ _)
      _ ≤ max M 0 * (exp (p * T') * exp (-p * t)) := by
          refine le_mul_of_one_le_right (le_max_right _ _) ?_
          rw [← exp_add, one_le_exp_iff]
          nlinarith
      _ = (max M 0 * exp (p * T')) * exp (-p * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

lemma combine_bounds {f g : ℝ → ℝ} {p₁ p₂ C₁ C₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hf : ∀ t, 1 < t → f t ≤ C₁ * exp (-p₁ * t)) (hg : ∀ t, 1 < t → g t ≤ C₂ * exp (-p₂ * t)) :
    ∃ p C, 0 < p ∧ 0 ≤ C ∧ (∀ t, 1 < t → f t ≤ C * exp (-p * t)) ∧
      (∀ t, 1 < t → g t ≤ C * exp (-p * t)) := by
  refine ⟨min p₁ p₂, max C₁ C₂, lt_min hp₁ hp₂, le_max_of_le_left hC₁, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine (hf t ht).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_left p₁ p₂]
  · refine (hg t ht).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_right p₁ p₂]

lemma even_logGrowth (a : UnitAddCircle) : LogGrowth (hurwitzEvenFEPair a).Λ₀ := by
  obtain ⟨p₁, hp₁, h₁⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂, hp₂, h₂⟩ := isBigO_atTop_cosKernel_sub a
  obtain ⟨C₁, hC₁, hb₁⟩ := exp_bound_of_isBigO
    ((continuousOn_evenKernel a).sub continuousOn_const) hp₁.le h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exp_bound_of_isBigO
    ((continuousOn_cosKernel a).sub continuousOn_const) hp₂.le h₂
  obtain ⟨p, C, hp, hC, hf, hg⟩ := combine_bounds hp₁ hp₂ hC₁ hC₂ hb₁ hb₂
  refine Λ₀_logGrowth _ hp hC (fun t ht => ?_) (fun t ht => ?_)
  · have : (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀ =
        ((evenKernel a t - if a = 0 then 1 else 0 : ℝ) : ℂ) := by
      simp only [hurwitzEvenFEPair, Function.comp_apply]
      split_ifs <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hf t ht
  · have : (hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀ =
        ((cosKernel a t - 1 : ℝ) : ℂ) := by
      simp [hurwitzEvenFEPair]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hg t ht

lemma odd_logGrowth (a : UnitAddCircle) : LogGrowth (hurwitzOddFEPair a).Λ₀ := by
  obtain ⟨p₁, hp₁, h₁⟩ := isBigO_atTop_oddKernel a
  obtain ⟨p₂, hp₂, h₂⟩ := isBigO_atTop_sinKernel a
  obtain ⟨C₁, hC₁, hb₁⟩ := exp_bound_of_isBigO (continuousOn_oddKernel a) hp₁.le h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exp_bound_of_isBigO (continuousOn_sinKernel a) hp₂.le h₂
  obtain ⟨p, C, hp, hC, hf, hg⟩ := combine_bounds hp₁ hp₂ hC₁ hC₂ hb₁ hb₂
  refine Λ₀_logGrowth _ hp hC (fun t ht => ?_) (fun t ht => ?_)
  · simpa [hurwitzOddFEPair, Complex.norm_real] using hf t ht
  · simpa [hurwitzOddFEPair, Complex.norm_real] using hg t ht

lemma completedHurwitzZetaEven₀_logGrowth (a : UnitAddCircle) :
    LogGrowth (completedHurwitzZetaEven₀ a) := by
  refine (((even_logGrowth a).comp (g := fun s => s / 2) le_rfl (fun s => ?_)).mul
    (LogGrowth.const (1 / 2))).congr (fun s => ?_)
  · rw [norm_div, Complex.norm_two, add_zero]
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaEven₀]; ring

lemma completedHurwitzZetaOdd_logGrowth (a : UnitAddCircle) :
    LogGrowth (completedHurwitzZetaOdd a) := by
  refine (((odd_logGrowth a).comp (g := fun s => (s + 1) / 2) zero_le_one (fun s => ?_)).mul
    (LogGrowth.const (1 / 2))).congr (fun s => ?_)
  · rw [norm_div, Complex.norm_two]
    have := norm_add_le s 1
    rw [norm_one] at this
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaOdd, WeakFEPair.Λ, hurwitzOddFEPair_f₀, hurwitzOddFEPair_g₀,
      smul_zero, sub_zero]
    ring

theorem completedLFunction_logGrowth {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : LogGrowth (DirichletCharacter.completedLFunction χ) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have h0 : χ 0 = 0 := χ.map_zero' hN
  have hsum : ∑ j, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hpow := LogGrowth.natCast_cpow_neg hNpos
  have hE : LogGrowth (fun s => ∑ j : ZMod N, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s) :=
    LogGrowth.sum _ (fun j _ => (LogGrowth.const (χ j)).mul
      (completedHurwitzZetaEven₀_logGrowth _))
  have hO : LogGrowth (fun s => ∑ j : ZMod N, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s) :=
    LogGrowth.sum _ (fun j _ => (LogGrowth.const (χ j)).mul
      (completedHurwitzZetaOdd_logGrowth _))
  refine ((hpow.mul hE).add (hpow.mul hO)).congr (fun s => ?_)
  rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_eq]
  simp only [h0, hsum, mul_zero, zero_div, sub_zero, ZMod.completedLFunction₀]

end Erdos985.Analytic.XiOrderAux

end

section



/-!
# The completed L-functions are entire of order ≤ 1

`xiZeta s = s (s - 1) Λ(s)` (Riemann's ξ up to a factor ½), written via Mathlib's entire
`completedRiemannZeta₀`, and `completedLFunction χ` for non-trivial primitive `χ`.
-/

open Complex

namespace Erdos985.Analytic

/-- Riemann's `ξ`, up to the factor `1/2`: `s (s - 1) Λ(s)`, extended to an entire function. -/
noncomputable def xiZeta (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xiZeta : Differentiable ℂ xiZeta := by
  unfold xiZeta
  have := differentiable_completedZeta₀
  fun_prop

theorem xiZeta_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * completedRiemannZeta s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [xiZeta, completedRiemannZeta_eq]
  field_simp
  ring

theorem xiZeta_zero : xiZeta 0 = 1 := by simp [xiZeta]

open XiOrderAux in
/-- Bridge from the `LogGrowth` class of `XiOrder` to the bound
`C * exp (C * ‖s‖ * log (‖s‖ + 2))`. -/
theorem growth_of_logGrowth {F : ℂ → ℂ} (hF : LogGrowth F) :
    ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by
  obtain ⟨K, a, b, ha, hb, h⟩ := hF
  have hK : 0 ≤ K := LogGrowth.nonneg_K h
  set lb := Real.log b
  have hlb : 0 ≤ lb := Real.log_nonneg (by linarith)
  set C₀ := a * (2 * lb + 1 + 2 * b)
  set D := a * (b * (lb + 1))
  refine ⟨max (K * Real.exp D) C₀, fun s => (h s).trans ?_⟩
  set u := ‖s‖
  have hu : 0 ≤ u := norm_nonneg s
  set ℓ := Real.log (u + 2)
  have hℓ2 : (1 / 2 : ℝ) ≤ ℓ := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hℓu : ℓ ≤ u + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u + 2 by linarith); linarith
  have hL : 0 ≤ u * ℓ := by positivity
  have h1 : Real.log (u + b) ≤ lb + ℓ := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h2 : u ≤ 2 * (u * ℓ) := by nlinarith
  have key : a * ((u + b) * Real.log (u + b)) ≤ C₀ * (u * ℓ) + D := by
    have e : (u + b) * Real.log (u + b) ≤ (2 * lb + 1 + 2 * b) * (u * ℓ) + b * (lb + 1) := by
      calc (u + b) * Real.log (u + b) ≤ (u + b) * (lb + ℓ) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = lb * u + u * ℓ + b * lb + b * ℓ := by ring
        _ ≤ lb * (2 * (u * ℓ)) + u * ℓ + b * lb + b * (2 * (u * ℓ) + 1) := by
            gcongr; linarith
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left e ha
    simp only [C₀, D]; nlinarith
  calc K * Real.exp (a * ((u + b) * Real.log (u + b)))
      ≤ K * Real.exp (C₀ * (u * ℓ) + D) := by gcongr
    _ = K * Real.exp D * Real.exp (C₀ * (u * ℓ)) := by
        rw [Real.exp_add]; ring
    _ ≤ max (K * Real.exp D) C₀ * Real.exp (max (K * Real.exp D) C₀ * (u * ℓ)) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hL))
          (Real.exp_pos _).le (le_max_of_le_left (by positivity))
    _ = _ := by ring_nf

theorem xiZeta_growth :
    ∃ C : ℝ, ∀ s : ℂ, ‖xiZeta s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by
  open XiOrderAux in
  have hid : LogGrowth (fun s : ℂ => s) := by
    refine ⟨1, 1, 3, zero_le_one, le_rfl, fun s => ?_⟩
    have h3 : 1 ≤ Real.log (‖s‖ + 3) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have := Real.add_one_le_exp ‖s‖
    have : ‖s‖ ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3) := by nlinarith [norm_nonneg s]
    have : Real.exp ‖s‖ ≤ Real.exp (1 * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  open XiOrderAux in
  have h : LogGrowth xiZeta :=
    (((hid.mul (hid.add (LogGrowth.const (-1)))).mul
      (completedHurwitzZetaEven₀_logGrowth 0)).add (LogGrowth.const 1)).congr fun s => by
        simp only [xiZeta, completedRiemannZeta₀]; ring
  exact growth_of_logGrowth h

theorem completedLFunction_growth {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ s : ℂ, ‖DirichletCharacter.completedLFunction χ s‖
      ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) :=
  growth_of_logGrowth (XiOrderAux.completedLFunction_logGrowth hχ)

theorem completedLFunction_zero_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) :
    DirichletCharacter.completedLFunction χ 0 ≠ 0 := by
  have h := hprim.completedLFunction_one_sub 1
  rw [sub_self] at h
  rw [h]
  refine mul_ne_zero (mul_ne_zero ?_ (DirichletCharacter.rootNumber_ne_zero hprim)) ?_
  · exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr (by exact_mod_cast NeZero.ne N)
  · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹
      (Or.inl (by simpa using hχ)) (by simp)

end Erdos985.Analytic

end

section



/-!
# Auxiliary facts for the explicit formula: zeros and term-by-term integration
-/

namespace Erdos985.Analytic.IdentityAux

open Complex MeasureTheory

/-- A function that is the pointwise sum of integrable functions with summable `L¹` norms
is integrable. -/
theorem integrable_of_hasSum {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f) (hF_int : ∀ i, Integrable (F i))
    (hF_sum : Summable fun i => ∫ t, ‖F i t‖) (hsum : ∀ t, HasSum (fun i => F i t) (f t)) :
    Integrable f := by
  refine ⟨hf, ?_⟩
  have h1 : ∀ t, ‖f t‖ₑ ≤ ∑' i, ‖F i t‖ₑ := fun t => by
    rw [← (hsum t).tsum_eq]; exact eNorm_tsum_le_tsum_eNorm
  unfold HasFiniteIntegral
  calc ∫⁻ t, ‖f t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ := lintegral_mono h1
    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum fun i => (hF_int i).1.eNorm
    _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖) := by
        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)]
    _ = ENNReal.ofReal (∑' i, ∫ t, ‖F i t‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _)
          hF_sum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

variable {N : ℕ} [NeZero N]

/-- Zeros of the completed L-function of a primitive nontrivial character lie in `0 < Re < 1`. -/
theorem zero_re_mem {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : DirichletCharacter.completedLFunction χ ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra h
    push Not at h
    have h1 : DirichletCharacter.completedLFunction χ (1 - (1 - ρ)) ≠ 0 := by
      rw [hprim.completedLFunction_one_sub]
      refine mul_ne_zero (mul_ne_zero ?_ (DirichletCharacter.rootNumber_ne_zero hprim)) ?_
      · exact (cpow_ne_zero_iff_of_exponent_ne_zero (by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith)).mpr
          (by exact_mod_cast NeZero.ne N)
      · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹
          (Or.inl (by simpa using hχ)) (by simp; linarith)
    exact h1 (by simpa using hρ)
  · by_contra h
    push Not at h
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h hρ

/-- Every zero has positive multiplicity. -/
theorem order_ne_zero {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : DirichletCharacter.completedLFunction χ ρ = 0) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ ≠ 0 := by
  have hd := DirichletCharacter.differentiable_completedLFunction hχ
  have han : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction χ) Set.univ :=
    hd.differentiableOn.analyticOnNhd isOpen_univ
  have h0 : analyticOrderAt (DirichletCharacter.completedLFunction χ) 0 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero.2 (Or.inr (completedLFunction_zero_ne_zero χ hχ hprim)))]
    exact ENat.zero_ne_top
  have htop := han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ ρ) h0
  intro hm
  have := Nat.cast_analyticOrderNatAt htop
  rw [hm, Nat.cast_zero, eq_comm, analyticOrderAt_eq_zero] at this
  rcases this with h | h
  · exact h (han ρ (Set.mem_univ _))
  · exact h hρ

/-- The zero set is countable. -/
theorem countable_zeros {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    Countable {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} := by
  have hs := (hadamard_logDeriv (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)).1 1 one_pos
  rw [← Set.countable_univ_iff]
  convert hs.countable_support
  symm
  rw [Function.support_eq_univ]
  intro ρ
  have hm := order_ne_zero hprim hχ ρ.2
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h => (zero_re_mem hprim hχ ρ.2).1.ne' (by simp [h])
  have : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.2 hρ0
  positivity

end Erdos985.Analytic.IdentityAux

end

section


/-!
# The contribution of a single zero to the explicit formula

On the line `s = 2 + t i` we study `(1/(s - ρ) - 1/(2 - ρ)) · x^s / (s(s+1))`: it is integrable,
its integral is `-2π · zeroTerm x ρ`, and its `L¹` norm is `O(x² ‖ρ‖^{-3/2})` for zeros in the
strip `0 < Re ρ < 1`.
-/

namespace Erdos985.Analytic.IdentityAux

open Complex MeasureTheory

/-- The weighted Perron kernel `x^s / (s(s+1))` on the line `Re s = 2`. -/
noncomputable def kern (x t : ℝ) : ℂ :=
  (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))

/-- The kernel with one extra pole at `ρ`. -/
noncomputable def resKern (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))

/-- The paired Hadamard term times the kernel. -/
noncomputable def pairTerm (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (1 / ((2 : ℂ) + t * I - ρ) - 1 / (2 - ρ)) * kern x t

lemma line_ne_zero' (t : ℝ) : (2 : ℂ) + t * I ≠ 0 := fun h => by
  have := congrArg re h; simp at this

lemma line_add_one_ne_zero' (t : ℝ) : (2 : ℂ) + t * I + 1 ≠ 0 := fun h => by
  have := congrArg re h; simp at this; norm_num at this

lemma line_sub_ne_zero' {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) : (2 : ℂ) + t * I - ρ ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith

lemma two_sub_ne_zero' {ρ : ℂ} (hρ : ρ.re < 2) : (2 : ℂ) - ρ ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith

lemma pairTerm_eq (x : ℝ) (ρ : ℂ) (t : ℝ) :
    pairTerm x ρ t = resKern x ρ t - (1 / (2 - ρ)) * kern x t := by
  unfold pairTerm resKern kern
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma integrable_kern {x : ℝ} (hx : 0 < x) : Integrable (kern x) := by
  have := PerronKernel.integrable_K 2 x two_pos hx
  unfold PerronKernel.K at this
  simp only [ofReal_ofNat] at this
  exact this

lemma integrable_resKern {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (resKern x ρ) := by
  have := perron_residue_integrable x 2 hx two_pos ρ (by simpa using hρ)
  simp only [ofReal_ofNat] at this
  exact this

lemma integrable_pairTerm {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (pairTerm x ρ) := by
  have : pairTerm x ρ = fun t => resKern x ρ t - (1 / (2 - ρ)) * kern x t :=
    funext (pairTerm_eq x ρ)
  rw [this]
  exact (integrable_resKern hx hρ).sub ((integrable_kern hx).const_mul _)

lemma integral_kern {x : ℝ} (hx : 1 ≤ x) :
    ∫ t, kern x t = 2 * Real.pi * (1 - 1 / (x : ℂ)) := by
  have h := PerronKernel.perron_kernel x 2 (by linarith) two_pos
  simp only [ofReal_ofNat] at h
  rw [show (∫ t, kern x t) = _ from h, ite_eq_left_iff.2 (fun h => absurd hx h)]
  push_cast
  ring

lemma integral_pairTerm (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re < 2) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ -1) :
    ∫ t, pairTerm (x : ℝ) ρ t = -(2 * Real.pi) * zeroTerm x ρ := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have h := perron_residue (x : ℝ) 2 hx' two_pos ρ (by simpa using hρ) hρ0 hρ1
  simp only [ofReal_ofNat, ofReal_natCast] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hR : ∫ t, resKern (x : ℝ) ρ t = 2 * Real.pi * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ
      + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ)) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
    simp [resKern]
  have hK := integral_kern hx'
  simp_rw [pairTerm_eq]
  rw [integral_sub (integrable_resKern hx0 hρ) ((integrable_kern hx0).const_mul _),
    integral_const_mul, hR, hK]
  simp only [ofReal_natCast]
  unfold zeroTerm
  ring

lemma norm_pairTerm_le {x : ℝ} {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) :
    ‖pairTerm x ρ t‖ ≤
      ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖
        / ‖(2 : ℂ) - ρ‖ := by
  have h0 := line_ne_zero' t
  have h1 := line_add_one_ne_zero' t
  have h2 := line_sub_ne_zero' hρ t
  have h3 := two_sub_ne_zero' hρ
  have heq : pairTerm x ρ t = ((2 - ((2 : ℂ) + t * I)) / ((2 : ℂ) + t * I)) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1)))
        / (2 - ρ) := by
    unfold pairTerm kern
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  gcongr
  calc ‖(2 - ((2 : ℂ) + t * I)) / ((2 : ℂ) + t * I)‖ * _ ≤ 1 * _ := by
        gcongr
        rw [norm_div, div_le_one (norm_pos_iff.2 h0)]
        have e : (2 : ℂ) - ((2 : ℂ) + t * I) = -(t * I) := by ring
        rw [e, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
        have := abs_im_le_norm ((2 : ℂ) + t * I)
        simpa using this
    _ = _ := one_mul _

/-- Uniform `L¹` bound for the paired term over zeros with `Re ρ < 1`. -/
theorem integral_norm_pairTerm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 0 →
      ∫ t, ‖pairTerm x ρ t‖ ≤ C * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := perron_pair_integral_norm_le (δ := 1) (θ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨3 * K, by positivity, fun x hx ρ hρ hρ0 => ?_⟩
  obtain ⟨hint, hbd⟩ := hK x 2 hx two_pos ρ (by norm_num; exact hρ.le)
  simp only [ofReal_ofNat] at hint hbd
  have hρ2 : ρ.re < 2 := by linarith
  have ha : 1 < ‖(2 : ℂ) - ρ‖ := by
    have := re_le_norm ((2 : ℂ) - ρ); simp at this; linarith
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  calc ∫ t, ‖pairTerm x ρ t‖
      ≤ ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖
          / ‖(2 : ℂ) - ρ‖ :=
        integral_mono (integrable_pairTerm hx hρ2).norm (hint.norm.div_const _)
          (norm_pairTerm_le hρ2)
    _ = (∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖)
          / ‖(2 : ℂ) - ρ‖ := integral_div _ _
    _ ≤ K * x ^ (2 : ℝ) * (1 + ‖ρ‖) ^ (-(1 / 2 : ℝ)) / ‖(2 : ℂ) - ρ‖ := by gcongr
    _ ≤ 3 * K * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
        have hle : ‖ρ‖ ≤ 3 * ‖(2 : ℂ) - ρ‖ := by
          have := norm_sub_le (2 : ℂ) ((2 : ℂ) - ρ)
          simp at this
          linarith
        have hsq : ‖ρ‖ ^ (1 / 2 : ℝ) ≤ (1 + ‖ρ‖) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
        rw [Real.rpow_neg (by positivity), Real.rpow_add hr, Real.rpow_one]
        have hp1 : 0 < (1 + ‖ρ‖) ^ (1 / 2 : ℝ) := by positivity
        have hp2 : 0 < ‖ρ‖ ^ (1 / 2 : ℝ) := by positivity
        have hxk : 0 ≤ K * x ^ (2 : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹ * (‖ρ‖ * ‖ρ‖ ^ (1 / 2 : ℝ))
            ≤ K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹
                * (3 * ‖(2 : ℂ) - ρ‖ * (1 + ‖ρ‖) ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = 3 * K * x ^ (2 : ℝ) * ‖(2 : ℂ) - ρ‖ := by
              field_simp

end Erdos985.Analytic.IdentityAux

end

section




namespace Erdos985.Analytic

open Complex ArithmeticFunction MeasureTheory IdentityAux
open scoped Classical

variable {N : ℕ} [NeZero N]

/-! ### Step B: the explicit formula (an exact identity) -/


end Erdos985.Analytic

end

section


/-!
# Bound for a single zero term

For `Re ρ = 1/2` and `x ≥ 1`:
`zeroTerm x ρ = 2/(ρ(2−ρ)) − (3/x)/((2−ρ)(1+ρ)) − x^ρ/(ρ(ρ+1))`, and `|2−ρ| = |ρ+1| ≥ |ρ|`.
-/

namespace Erdos985.Analytic.BoundsAux

open Complex

lemma zeroTerm_eq (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    zeroTerm x ρ = 2 / (ρ * (2 - ρ)) - (3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))
      - (x : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
  have h0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
  have h2 : (2 : ℂ) - ρ ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [hρ] at this; norm_num at this
  have h1 : (1 : ℂ) + ρ ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [hρ] at this; norm_num at this
  have h1' : ρ + 1 ≠ 0 := by rwa [add_comm]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  unfold zeroTerm
  rw [cpow_neg_one]
  field_simp
  ring

lemma norm_two_sub_eq {ρ : ℂ} (hρ : ρ.re = 1 / 2) : ‖(2 : ℂ) - ρ‖ = ‖ρ + 1‖ := by
  rw [← Complex.norm_conj (ρ + 1)]
  congr 1
  apply Complex.ext <;> norm_num [hρ]

lemma norm_le_norm_add_one {ρ : ℂ} (hρ : ρ.re = 1 / 2) : ‖ρ‖ ≤ ‖ρ + 1‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply, hρ]
  norm_num

end Erdos985.Analytic.BoundsAux

namespace Erdos985.Analytic

open Complex BoundsAux

theorem norm_zeroTerm_le' (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖zeroTerm x ρ‖ ≤ (√(x : ℝ) + 2 + 3 / x) / ‖ρ * (ρ + 1)‖ := by
  have h0 : ρ ≠ 0 := fun h => by rw [h] at hρ; norm_num at hρ
  have h1' : ρ + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [hρ] at this; norm_num at this
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hP : 0 < ‖ρ * (ρ + 1)‖ := norm_pos_iff.mpr (mul_ne_zero h0 h1')
  have hn0 : 0 < ‖ρ‖ := norm_pos_iff.mpr h0
  have hn1 : 0 < ‖ρ + 1‖ := norm_pos_iff.mpr h1'
  have e2 := norm_two_sub_eq hρ
  have hle := norm_le_norm_add_one hρ
  rw [zeroTerm_eq x hx hρ]
  have t1 : ‖2 / (ρ * (2 - ρ))‖ = 2 / ‖ρ * (ρ + 1)‖ := by
    rw [norm_div, norm_mul, norm_mul, e2]; simp
  have t2 : ‖(3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))‖ ≤ (3 / x) / ‖ρ * (ρ + 1)‖ := by
    rw [norm_div, norm_mul, norm_mul, e2, add_comm 1 ρ, norm_div]
    simp only [Complex.norm_natCast, Complex.norm_ofNat]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hle hn1.le
  have t3 : ‖(x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ = √(x : ℝ) / ‖ρ * (ρ + 1)‖ := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega), hρ, Real.sqrt_eq_rpow]
  calc _ ≤ ‖2 / (ρ * (2 - ρ)) - (3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))‖
          + ‖(x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ := norm_sub_le _ _
    _ ≤ ‖2 / (ρ * (2 - ρ))‖ + ‖(3 / (x : ℂ)) / ((2 - ρ) * (1 + ρ))‖
          + ‖(x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 2 / ‖ρ * (ρ + 1)‖ + (3 / x) / ‖ρ * (ρ + 1)‖ + √(x : ℝ) / ‖ρ * (ρ + 1)‖ := by
          rw [t1, t3]; linarith
    _ = _ := by field_simp; ring

end Erdos985.Analytic

end

section


/-!
# `‖L'/L(2, χ)‖ ≤ Σ Λ(n)/n² ≤ 0.6`

With `S = Σ Λ(n)/n²`, `Z = Σ 1/n² = π²/6` and `D = Σ log n/n²`, the identity `Λ ⋆ 1 = log`
gives `S · Z = D`. We bound `D ≤ 0.962` by the exact partial sum up to `n = 6` and the
telescoping tail `log n/n² ≤ G(n−1) − G(n)` with `G(x) = (log x + 1)/x`.
-/

set_option linter.unusedSimpArgs false

open Real ArithmeticFunction

namespace Erdos985.Analytic.BoundsAux

lemma term_eq2 (f : ℕ → ℝ) (n : ℕ) :
    LSeries.term (fun n => (f n : ℂ)) 2 n = ((f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_ofNat]
    push_cast
    rfl

lemma lseries_eq2 (f : ℕ → ℝ) :
    LSeries (fun n => (f n : ℂ)) 2 = ((∑' n : ℕ, f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact tsum_congr (term_eq2 f)

lemma summable_of_lseries2 (f : ℕ → ℝ) (h : LSeriesSummable (fun n => (f n : ℂ)) 2) :
    Summable fun n : ℕ => f n / (n : ℝ) ^ 2 := by
  have : LSeries.term (fun n => (f n : ℂ)) 2 =
      fun n => ((f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := funext (term_eq2 f)
  rw [LSeriesSummable, this] at h
  exact Complex.summable_ofReal.mp h

lemma re2 : 1 < (2 : ℂ).re := by norm_num


lemma summable_log2 : Summable fun n : ℕ => Real.log n / (n : ℝ) ^ 2 := by
  refine summable_of_lseries2 (fun n => Real.log n) ?_
  have := (LSeriesSummable_vonMangoldt re2).convolution (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at this
  convert this using 2 with n
  simp [Complex.natCast_log]

lemma mul_eq2 :
    (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2) * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) =
      ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := by
  have h := LSeries_convolution' (LSeriesSummable_vonMangoldt re2)
    (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at h
  have e1 := lseries_eq2 (fun n => (Λ n : ℝ))
  have e2 := lseries_eq2 (fun _ => (1 : ℝ))
  have e3 := lseries_eq2 (fun n : ℕ => Real.log n)
  have h1 : (1 : ℕ → ℂ) = fun _ => ((1 : ℝ) : ℂ) := by ext; simp
  have h3 : (fun n : ℕ => Complex.log n) = fun n : ℕ => ((Real.log n : ℝ) : ℂ) := by
    ext n; simp [Complex.natCast_log]
  rw [h1, h3, e1, e2, e3] at h
  exact_mod_cast h.symm

lemma g2_anti {c y : ℝ} (hc : 2 ≤ c) (hcy : c ≤ y) :
    Real.log y / y ^ 2 ≤ Real.log c / c ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hy0 : 0 < y := by linarith
  have hL : 2 / 3 ≤ Real.log c := by
    have := Real.log_le_log (by norm_num) hc
    linarith [Real.log_two_gt_d9]
  have hlog : Real.log y - Real.log c ≤ y / c - 1 := by
    rw [← Real.log_div hy0.ne' hc0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hlog' : (Real.log y - Real.log c) * c ≤ y - c := by
    have : y / c - 1 = (y - c) / c := by field_simp
    rw [this, le_div_iff₀ hc0] at hlog; exact hlog
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ y - c := by linarith
  -- log y * c^2 ≤ log c * c^2 + (y - c) c ≤ log c * y^2
  have : (y - c) * c ≤ Real.log c * (y - c) * (y + c) := by
    have : c ≤ Real.log c * (y + c) := by nlinarith
    nlinarith
  nlinarith

noncomputable def G2 (x : ℝ) : ℝ := (Real.log x + 1) / x

lemma hasDerivAt_G2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt G2 (-(Real.log t / t ^ 2)) t := by
  have h1 : HasDerivAt (fun x => Real.log x + 1) (t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').add_const 1
  have := h1.div (hasDerivAt_id' t) ht.ne'
  unfold G2
  convert this using 1
  field_simp
  ring

lemma d2_step {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x + 1) / (x + 1) ^ 2 ≤ G2 x - G2 (x + 1) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope G2 (fun t => -(Real.log t / t ^ 2))
    (by linarith : x < x + 1)
    (fun t ht => (hasDerivAt_G2 (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_G2 (by linarith [ht.1]))
  have : G2 x - G2 (x + 1) = Real.log c / c ^ 2 := by
    rw [show x + 1 - x = 1 by ring, div_one] at hcd
    linarith
  rw [this]
  exact g2_anti (by linarith [hc.1]) hc.2.le

lemma G2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ G2 x := by
  unfold G2
  have := Real.log_nonneg hx
  have : 0 < x := by linarith
  positivity

lemma d2_tail (K : ℕ) (hK : 3 ≤ K) :
    ∑' i : ℕ, Real.log ((i + K : ℕ) : ℝ) / (((i + K : ℕ) : ℝ)) ^ 2 ≤ G2 ((K : ℝ) - 1) := by
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  refine Real.tsum_le_of_sum_range_le (fun i => ?_) (fun M => ?_)
  · have : (1 : ℝ) ≤ ((i + K : ℕ) : ℝ) := by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have := Real.log_nonneg this
    positivity
  · have htel := Finset.sum_range_sub' (fun i : ℕ => G2 ((K : ℝ) - 1 + i)) M
    simp only [Nat.cast_zero, add_zero] at htel
    have hG : 0 ≤ G2 ((K : ℝ) - 1 + M) :=
      G2_nonneg (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (le_of_eq_of_le htel (by linarith))
    have hx : (2 : ℝ) ≤ (K : ℝ) - 1 + i := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have := d2_step hx
    push_cast
    rw [show (K : ℝ) - 1 + ((i : ℝ) + 1) = (K : ℝ) - 1 + i + 1 by ring,
      show (i : ℝ) + K = (K : ℝ) - 1 + i + 1 by ring]
    exact this

lemma D2_le : ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 ≤ 0.962 := by
  obtain ⟨l2, l3, l5, -, -, -, -, -⟩ := ConstantsAux.log_primes_le
  have hD := (summable_log2.sum_add_tsum_nat_add 7).symm
  have hdt := d2_tail 7 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hD
  norm_num at hD hdt
  unfold G2 at hdt
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num]; simp [Real.log_mul, Real.log_pow]
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num]; simp [Real.log_mul, Real.log_pow]
  rw [hD]
  norm_num [e4, e6] at hdt ⊢
  linarith

lemma S2_le : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 ≤ 0.6 := by
  have hmul := mul_eq2
  have hZ : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hD := D2_le
  have hS : 0 ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 :=
    tsum_nonneg fun n => div_nonneg vonMangoldt_nonneg (by positivity)
  rw [hZ] at hmul
  have hpi : (1.643 : ℝ) ≤ π ^ 2 / 6 := by
    nlinarith [Real.pi_gt_d2, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le]
  set S := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2
  by_contra h
  have h' := (not_le.mp h).le
  nlinarith [mul_le_mul h' hpi (by norm_num) hS]

end Erdos985.Analytic.BoundsAux

namespace Erdos985.Analytic

open Complex BoundsAux

variable {N : ℕ} [NeZero N]


end Erdos985.Analytic

end

section


/-!
# The series `ψ(w) − ψ(1) = Σ_k (1/(k+1) − 1/(k+w))`

For real `x` this follows from the recurrence `ψ(x+n) = ψ(x) + Σ_{k<n} 1/(x+k)` and the bounds
`log (x−1) ≤ ψ(x) ≤ log x` (convexity of `log Γ`), which give `ψ(x+n) − ψ(1+n) → 0`.
The complex case `Re w > 1/2` follows by the identity theorem.
-/

open Complex Filter Topology Set

namespace Erdos985.Analytic.BoundsAux

/-- Real logarithmic derivative of `Γ`. -/
noncomputable def rD (x : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) x

lemma digamma_ofReal {x : ℝ} (hx : 0 < x) : digamma (x : ℂ) = (rD x : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have hneR : ∀ m : ℕ, x ≠ -m := fun m h => by linarith [m.cast_nonneg (α := ℝ)]
  have h1 := ((Complex.differentiableAt_Gamma _ hne).hasDerivAt).comp_ofReal
  have h2 := ((Real.differentiableAt_Gamma hneR).hasDerivAt).ofReal_comp
  have heq : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t => ((Real.Gamma t : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [heq] at h1
  have hd := h1.unique h2
  rw [digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal, rD, Function.comp_def,
    deriv.log (Real.differentiableAt_Gamma hneR) (Real.Gamma_pos_of_pos hx).ne']
  push_cast
  rfl

lemma rD_bounds {x : ℝ} (hx : 1 < x) : Real.log (x - 1) ≤ rD x ∧ rD x ≤ Real.log x := by
  let f := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec (y : ℝ) (hy : 0 < y) : f (y + 1) = f y + Real.log y := by
    simp only [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have hder {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ f y := by
    refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_)) <;>
    exact fun m ↦ ne_of_gt (by linarith [m.cast_nonneg (α := ℝ)])
  constructor
  · refine (le_of_eq ?_).trans (hc.slope_le_deriv (mem_Ioi.mpr (by linarith : (0:ℝ) < x - 1))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x)) (by linarith) (hder (by linarith)))
    rw [slope_def_field, show x - (x - 1) = (1:ℝ) by ring, div_one]
    have := h_rec (x - 1) (by linarith)
    rw [show x - 1 + 1 = x by ring] at this
    linarith
  · refine (hc.deriv_le_slope (mem_Ioi.mpr (by linarith : (0:ℝ) < x))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x + 1)) (by linarith) (hder (by linarith))).trans
      (le_of_eq ?_)
    rw [slope_def_field, show x + 1 - x = (1:ℝ) by ring, div_one, h_rec x (by linarith)]
    ring

lemma log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ a / b - 1 := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

lemma tendsto_rD_sub {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => rD (x + n) - rD (1 + n)) atTop (𝓝 0) := by
  have hC := tendsto_const_div_atTop_nhds_zero_nat (x + 4)
  have hC' := hC.neg
  rw [neg_zero] at hC'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hC' hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨l1, -⟩ := rD_bounds (x := x + n) (by linarith)
    obtain ⟨-, u2⟩ := rD_bounds (x := 1 + n) (by linarith)
    have := log_sub_log_le (a := 1 + n) (b := x + n - 1) (by linarith) (by linarith)
    have hq : (1 + n) / (x + n - 1) - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨-, u1⟩ := rD_bounds (x := x + n) (by linarith)
    obtain ⟨l2, -⟩ := rD_bounds (x := 1 + n) (by linarith)
    rw [show 1 + (n : ℝ) - 1 = n by ring] at l2
    have := log_sub_log_le (a := x + n) (b := n) (by linarith) (by linarith)
    have hq : (x + n) / n - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith

lemma norm_term_le {w : ℂ} (hw : 1 / 2 < w.re) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖ ≤ 2 * (‖w‖ + 1) / ((k : ℝ) + 1) ^ 2 := by
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hre : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp
    linarith [k.cast_nonneg (α := ℝ)]
  have hkw : ((k : ℂ) + w) ≠ 0 := by
    intro h; rw [h, norm_zero] at hre; linarith [k.cast_nonneg (α := ℝ)]
  rw [div_sub_div _ _ hk1 hkw, norm_div, norm_mul]
  have e1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [e1]
  have hnum : ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ ≤ ‖w‖ + 1 := by
    rw [show 1 * ((k : ℂ) + w) - (k + 1) * 1 = w - 1 by ring]
    exact (norm_sub_le _ _).trans (by simp)
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ‖w‖ + 1 := by positivity
  calc ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ * ((k : ℝ) + 1) ^ 2
      ≤ (‖w‖ + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr
    _ ≤ 2 * (‖w‖ + 1) * (((k : ℝ) + 1) * ‖(k : ℂ) + w‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 2 * (‖w‖ + 1) * ((k : ℝ) + 1))]

lemma summable_inv_sq_succ : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

lemma summable_term {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w) := by
  refine Summable.of_norm_bounded ?_ (norm_term_le hw)
  exact (summable_inv_sq_succ.mul_left (2 * (‖w‖ + 1))).congr (fun k => by ring)

lemma hasSum_digamma_real {x : ℝ} (hx : 1 / 2 < x) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) (digamma x - digamma 1) := by
  have hx0 : 0 < x := by linarith
  have hx' : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have h1' : ∀ m : ℕ, (1 : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) =
      (digamma x - digamma 1) - (digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) := by
    intro n
    push_cast
    rw [digamma_apply_add_nat hx' n, digamma_apply_add_nat h1' n, Finset.sum_sub_distrib]
    simp only [one_div, add_comm (1 : ℂ), add_comm (x : ℂ)]
    ring
  have hs := summable_term (w := (x : ℂ)) (by simpa using hx)
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [hpart]
  rw [show nhds (digamma (x : ℂ) - digamma 1) = nhds (digamma (x : ℂ) - digamma 1 - 0) by simp]
  refine tendsto_const_nhds.sub ?_
  have : (fun n : ℕ => digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) =
      fun n : ℕ => ((rD (x + n) - rD (1 + n) : ℝ) : ℂ) := by
    funext n
    rw [digamma_ofReal (by positivity), digamma_ofReal (by positivity)]
    push_cast; ring
  rw [this, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_rD_sub hx0)

lemma differentiableOn_digamma :
    DifferentiableOn ℂ digamma {z : ℂ | 0 < z.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hne : ∀ z ∈ {z : ℂ | 0 < z.re}, ∀ m : ℕ, z ≠ -m := fun z hz m h => by
    rw [h] at hz; simp at hz; linarith [m.cast_nonneg (α := ℝ)]
  have hG : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Complex.differentiableAt_Gamma z (hne z hz)).differentiableWithinAt
  have : digamma = fun z => deriv Gamma z / Gamma z := by
    funext z; rw [digamma_def, logDeriv_apply]
  rw [this]
  exact (hG.deriv ho).div hG (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

lemma differentiableOn_tsum_term (R : ℝ) :
    DifferentiableOn ℂ (fun z => ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)))
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R) := by
  refine differentiableOn_tsum_of_summable_norm (u := fun k : ℕ => 2 * (R + 1) / ((k : ℝ) + 1) ^ 2)
    (F := fun (k : ℕ) (z : ℂ) => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
    ?_ (fun k => ?_) ((isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball)
    (fun k z hz => ?_)
  · exact (summable_inv_sq_succ.mul_left (2 * (R + 1))).congr (fun k => by ring)
  · intro z hz
    have hkz : (k : ℂ) + z ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      have h2 : 1 / 2 < z.re := hz.1
      simp only [add_re, natCast_re, zero_re] at h1
      linarith [k.cast_nonneg (α := ℝ)]
    have : DifferentiableAt ℂ (fun z : ℂ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) z := by
      fun_prop (disch := exact hkz)
    exact this.differentiableWithinAt
  · refine (norm_term_le hz.1 k).trans ?_
    have hz2 : ‖z‖ < R := by simpa using hz.2
    gcongr

lemma frequently_eq_one :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), (digamma z - digamma 1) =
      ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) := by
  let u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => ?_)⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ))
      rw [add_zero] at this
      have := (Complex.continuous_ofReal.tendsto _).comp this
      simpa [u, Function.comp_def] using this
    · simp only [mem_compl_iff, mem_singleton_iff, u]
      intro h
      have h1 := congrArg Complex.re h
      simp only [ofReal_re, one_re] at h1
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine hu.frequently (Frequently.of_forall (fun n => ?_))
  have hx : 1 / 2 < (1 + 1 / ((n : ℝ) + 1)) := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact (hasSum_digamma_real hx).tsum_eq.symm

theorem hasSum_digamma {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) (digamma w - digamma 1) := by
  have hUo : IsOpen ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected
  have hF : DifferentiableOn ℂ (fun z => digamma z - digamma 1)
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := by
    refine (differentiableOn_digamma.mono (fun z hz => ?_)).sub_const _
    have h : 1 / 2 < z.re := hz.1
    show 0 < z.re
    linarith
  have h1U : (1 : ℂ) ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ⟨by norm_num, by rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith [norm_nonneg w]⟩
  have heq := (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_tsum_term _).analyticOnNhd hUo) hUc h1U frequently_eq_one
  have hwU : w ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := ⟨hw, by simp⟩
  have := heq hwU
  simp only at this
  rw [this]
  exact (summable_term hw).hasSum

end Erdos985.Analytic.BoundsAux

end

section


/-!
# The residue sum for the gamma part, and its bound

`tau x m` is the contribution `(1/(2+m))(1 − 1/x) − Res(−m)` of the digamma pole at `−m`,
where `Res(w) = (1/2πi)∫ x^s/((s−w)s(s+1)) ds`. We show `|Σ_k tau x (2k+a)| ≤ log x + 1`.
-/

open Filter Topology

namespace Erdos985.Analytic.BoundsAux

/-- Contribution of the pole `w = −m` to the gamma part. -/
noncomputable def tau (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x)
  else if m = 1 then (1 - 1 / x) / 3 - (1 - 1 / x - 1 / x * Real.log x)
  else (1 - 1 / x) / (2 + m) - ((1 / x) ^ m / (m * (m - 1)) + 1 / m - (1 / x) / (m - 1))

lemma core_ge (y p M K : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ y) (hK : 0 ≤ K) (hM : 2 * (K + 1) ≤ M) :
    -(1 / 2) * (1 / ((K + 1) * (K + 2))) ≤
      (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1)) := by
  have h1 : M - 1 ≠ 0 := by intro h; linarith
  have h2 : M ≠ 0 := by intro h; linarith
  have h3 : 2 + M ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1))
      - -(1 / 2) * (1 / ((K + 1) * (K + 2))) =
      ((M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) + (K + 1) * (K + 2) * (4 * M - 4) * y
        + 2 * (K + 1) * (K + 2) * (M + 2) * (y - p)) / (2 * M * (K + 1) * (K + 2) * (M - 1) * (2 + M)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  have hy : 0 ≤ y := hp0.trans hp
  apply div_nonneg
  · have : 0 ≤ M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K := by nlinarith
    have : 0 ≤ (M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) := mul_nonneg (by linarith) this
    have : 0 ≤ (K + 1) * (K + 2) * (4 * M - 4) * y :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hy
    have : 0 ≤ 2 * (K + 1) * (K + 2) * (M + 2) * (y - p) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  · have : 0 ≤ M - 1 := by linarith
    have : 0 ≤ M := by linarith
    positivity

lemma core_even (y p K : ℝ) (hp0 : 0 ≤ p) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    (1 - y) / (2 + 2 * (K + 1)) - (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1))
      - y / (2 * (K + 1) - 1)) ≤ (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) := by
  have h1 : 2 * K + 1 ≠ 0 := by intro h; linarith
  have h1' : 2 * (K + 1) - 1 ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + 2 * (K + 1)) -
      (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1)) - y / (2 * (K + 1) - 1))) =
      (K * p + 3 * K * y + 2 * p) / (2 * (K + 1) * (K + 2) * (2 * K + 1)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

lemma core_odd (y p K : ℝ) (hp0 : 0 ≤ p) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    (1 - y) / (2 + (2 * (K + 1) + 1)) - (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1))
      + 1 / (2 * (K + 1) + 1) - y / (2 * (K + 1) + 1 - 1))
      ≤ 3 * y / 4 * (1 / ((K + 1) * (K + 2))) := by
  have h1 : 2 * K + 3 ≠ 0 := by intro h; linarith
  have h2 : 2 * K + 5 ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : 3 * y / 4 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + (2 * (K + 1) + 1)) -
      (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1)) + 1 / (2 * (K + 1) + 1)
        - y / (2 * (K + 1) + 1 - 1))) =
      (4 * K ^ 2 * p + 8 * K ^ 2 + 18 * K * p + 6 * K * y + 24 * K + 20 * p + 9 * y + 16) /
        (4 * (K + 1) * (K + 2) * (2 * K + 3) * (2 * K + 5)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

lemma tau_ge (x : ℝ) (hx : 1 ≤ x) (k : ℕ) (m : ℕ) (hm : 2 * (k + 1) ≤ m) :
    -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ tau x m := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  have hy0 : 0 < 1 / x := by positivity
  have hy1 : 1 / x ≤ 1 := by rw [div_le_one (by linarith)]; exact hx
  exact core_ge _ _ _ _ (by positivity) (pow_le_of_le_one hy0.le hy1 hm0) (Nat.cast_nonneg k)
    (by exact_mod_cast hm)

lemma tau_le_even (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hm0 : 2 * (k + 1) ≠ 0 := by omega
  have hm1 : 2 * (k + 1) ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  have hy0 : 0 < 1 / x := by positivity
  have := core_even (1 / x) ((1 / x) ^ (2 * (k + 1))) k (by positivity) hy0.le (Nat.cast_nonneg k)
  push_cast
  exact this

lemma tau_le_odd (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    tau x (2 * (k + 1) + 1) ≤ 3 * (1 / x) / 4 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hm0 : 2 * (k + 1) + 1 ≠ 0 := by omega
  have hm1 : 2 * (k + 1) + 1 ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  have hy0 : 0 < 1 / x := by positivity
  have := core_odd (1 / x) ((1 / x) ^ (2 * (k + 1) + 1)) k (by positivity) hy0.le
    (Nat.cast_nonneg k)
  push_cast
  exact this

lemma hasSum_u : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hps : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    have := Finset.sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1)) n
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp
    ring
  simp_rw [hps]
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  simpa using this

theorem tsum_tau_bound (x : ℝ) (hx : 1 ≤ x) (a : ℕ) (ha : a ≤ 1) :
    Summable (fun k : ℕ => tau x (2 * k + a)) ∧
      |∑' k : ℕ, tau x (2 * k + a)| ≤ Real.log x + 1 := by
  set y := 1 / x with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by linarith)]; exact hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hL1 : 1 - y ≤ Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < x)
    rwa [hy, one_div]
  set u : ℕ → ℝ := fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => by positivity
  -- B is the upper constant
  set B : ℝ := if a = 0 then (3 * y - 1) / 2 else 3 * y / 4 with hB
  have hup : ∀ k : ℕ, tau x (2 * (k + 1) + a) ≤ B * u k := by
    intro k
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · simp only [hB, ↓reduceIte]; exact tau_le_even x hx k
    · simp only [hB, one_ne_zero, ite_false]; exact tau_le_odd x hx k
  have hlo : ∀ k : ℕ, -(1 / 2) * u k ≤ tau x (2 * (k + 1) + a) :=
    fun k => tau_ge x hx k _ (by omega)
  have hB1 : |B| ≤ 1 := by
    rw [hB]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hg : Summable (fun k : ℕ => tau x (2 * (k + 1) + a)) := by
    refine Summable.of_norm_bounded hasSum_u.summable (fun k => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hup k
    have h2 := hlo k
    have h3 : B * u k ≤ u k := by
      have := (abs_le.mp hB1).2
      nlinarith [hu0 k]
    constructor <;> nlinarith [hu0 k]
  have hS : Summable (fun k : ℕ => tau x (2 * k + a)) := by
    exact (summable_nat_add_iff 1).mp hg
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have e1 : (fun k : ℕ => tau x (2 * (k + 1) + a)) = fun k : ℕ => tau x (2 * (k + 1) + a) := rfl
  have hle : ∑' k : ℕ, tau x (2 * (k + 1) + a) ≤ B := by
    have := Summable.tsum_le_tsum hup hg (hasSum_u.summable.mul_left B)
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  have hge : -(1 / 2) ≤ ∑' k : ℕ, tau x (2 * (k + 1) + a) := by
    have := Summable.tsum_le_tsum hlo (hasSum_u.summable.mul_left _) hg
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · simp only [hB, ite_true] at hle
    simp only [mul_zero, add_zero, tau, ite_true] at hle hge ⊢
    rw [← hy] at *
    rw [abs_le]; constructor <;> linarith
  · simp only [hB, one_ne_zero, ite_false] at hle
    simp only [mul_zero, zero_add, tau, ite_true, one_ne_zero, ite_false] at hle hge ⊢
    rw [← hy] at *
    have hyL : y * Real.log x ≤ Real.log x := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hy0.le hL]

end Erdos985.Analytic.BoundsAux

end

section




/-!
# `‖gammaPart χ x‖ ≤ log x + 1`

`G(s) − G(2) = Σ_k (1/(2+m_k) − 1/(s+m_k))` with `m_k = 2k + a` (digamma series). Integrating
term by term against `x^s/(s(s+1))` on `Re s = 2` and evaluating each term by the Perron residue
formulas gives `gammaPart χ x = Σ_k tau x m_k`, which is bounded in `GammaSum`.
-/

open Complex MeasureTheory Filter Topology

namespace Erdos985.Analytic.BoundsAux

lemma parity_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) : parity χ ≤ 1 := by
  unfold parity; split_ifs <;> norm_num

lemma hasSum_gammaLogDeriv {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => 1 / (2 + ((2 * k + parity χ : ℕ) : ℂ))
        - 1 / (s + ((2 * k + parity χ : ℕ) : ℂ)))
      (gammaLogDeriv χ s - gammaLogDeriv χ 2) := by
  have ha0 : (0 : ℝ) ≤ (parity χ : ℝ) := Nat.cast_nonneg _
  have hw : 1 / 2 < ((s + (parity χ : ℂ)) / 2).re := by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have hw2 : 1 / 2 < ((2 + (parity χ : ℂ)) / 2).re := by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have h := ((hasSum_digamma hw).sub (hasSum_digamma hw2)).mul_left (1 / 2)
  unfold gammaLogDeriv
  convert h using 1
  · funext k
    have hh (u z : ℂ) : 1 / 2 * (1 / (u + z / 2)) = 1 / (2 * u + z) := by
      rw [one_div_mul_one_div]; congr 1; ring
    rw [show (1 / 2 : ℂ) * (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (s + (parity χ : ℂ)) / 2)
        - (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (2 + (parity χ : ℂ)) / 2)))
        = 1 / 2 * (1 / ((k : ℂ) + (2 + (parity χ : ℂ)) / 2))
          - 1 / 2 * (1 / ((k : ℂ) + (s + (parity χ : ℂ)) / 2)) by ring, hh, hh]
    push_cast
    congr 1 <;> congr 1 <;> ring
  · ring

/-- The `m`-th term of the gamma-part integrand. -/
noncomputable def gTerm (x : ℕ) (m : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 + (m : ℂ)) - 1 / (((2 : ℂ) + t * I) + (m : ℂ))) * (x : ℂ) ^ ((2 : ℂ) + t * I)
    / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))

lemma gTerm_eq (x m : ℕ) (t : ℝ) : gTerm x m t =
    1 / (2 + (m : ℂ)) * ((x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))
    - (x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h0 : (2 : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1 : (2 : ℂ) + t * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (2 : ℂ) + t * I + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (2 : ℂ) + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  unfold gTerm
  rw [sub_neg_eq_add]
  field_simp

lemma hw_m (m : ℕ) : (-(m : ℂ)).re < 2 := by
  simp only [neg_re, natCast_re]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

lemma integrable_gTerm (x : ℕ) (hx : 1 ≤ x) (m : ℕ) : Integrable (gTerm x m) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hK := PerronAux.integrable_cesaro_kernel (x := (x : ℝ)) (c := 2) hx0 two_pos
  have hP := PerronAux.integrable_perron_kernel (x := (x : ℝ)) (c := 2) hx0 two_pos (hw_m m)
  simp only [ofReal_natCast, ofReal_ofNat] at hK hP
  rw [show gTerm x m = _ from funext (gTerm_eq x m)]
  exact (hK.const_mul _).sub hP

lemma integral_gTerm (x : ℕ) (hx : 1 ≤ x) (m : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, gTerm x m t = (tau x m : ℂ) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hK := PerronAux.integrable_cesaro_kernel (x := (x : ℝ)) (c := 2) hx0 two_pos
  have hP := PerronAux.integrable_perron_kernel (x := (x : ℝ)) (c := 2) hx0 two_pos (hw_m m)
  have hC := perron_cesaro (x : ℝ) 2 hx0 two_pos
  simp only [ofReal_natCast, ofReal_ofNat] at hK hP hC
  rw [show gTerm x m = _ from funext (gTerm_eq x m), integral_sub (hK.const_mul _) hP,
    integral_const_mul, mul_sub, mul_left_comm, hC,
    max_eq_right (show (0 : ℝ) ≤ 1 - 1 / (x : ℝ) by
      rw [sub_nonneg, div_le_one hx0]; exact hx1)]
  rcases m with _ | _ | m
  · have hR := perron_residue_zero (x : ℝ) 2 hx1 two_pos (-((0 : ℕ) : ℂ)) (by simp)
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hR := perron_residue_neg_one (x : ℝ) 2 hx1 two_pos (-((0 + 1 : ℕ) : ℂ)) (by simp)
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte, zero_add, one_ne_zero]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hM : (2 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hw0 : -((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hw1 : -((m + 1 + 1 : ℕ) : ℂ) ≠ -1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hR := perron_residue (x : ℝ) 2 hx1 two_pos _ (hw_m (m + 1 + 1)) hw0 hw1
    simp only [ofReal_natCast, ofReal_ofNat] at hR
    rw [hR]
    have h0 : m + 1 + 1 ≠ 0 := by omega
    have h1 : m + 1 + 1 ≠ 1 := by omega
    simp only [tau, h0, h1, ↓reduceIte]
    rw [cpow_neg, cpow_natCast, cpow_neg_one]
    push_cast
    have e1 : (m : ℂ) + 1 + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e2 : (m : ℂ) + 1 + 1 - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e3 : (2 : ℂ) + ((m : ℂ) + 1 + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e4 : -((m : ℂ) + 1 + 1) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e5 : 1 + -((m : ℂ) + 1 + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e6 : (x : ℂ) ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hxC
    simp only [one_div, inv_pow]
    field_simp
    ring

lemma norm_gTerm_le (x m : ℕ) (t : ℝ) :
    ‖gTerm x m t‖ ≤ 1 / (2 + m) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h0 : (2 : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1 : (2 : ℂ) + t * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (2 : ℂ) + t * I + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (2 : ℂ) + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e : gTerm x m t = (((2 : ℂ) + t * I - 2) / ((2 : ℂ) + t * I)) * (1 / (2 + (m : ℂ))) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))) := by
    unfold gTerm
    rw [sub_neg_eq_add]
    field_simp
    ring
  rw [e, norm_mul, norm_mul]
  have hq : ‖((2 : ℂ) + t * I - 2) / ((2 : ℂ) + t * I)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr h0)]
    have : (2 : ℂ) + t * I - 2 = t * I := by ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := Complex.abs_im_le_norm ((2 : ℂ) + t * I)
    simpa using this
  have hn : ‖1 / (2 + (m : ℂ))‖ = 1 / (2 + m) := by
    rw [norm_div, norm_one]
    congr 1
    exact_mod_cast Complex.norm_natCast (2 + m)
  rw [hn]
  have := norm_nonneg ((x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1)))
  have : 0 ≤ 1 / (2 + (m : ℝ)) := by positivity
  calc _ ≤ 1 * (1 / (2 + (m : ℝ))) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := by gcongr
    _ = _ := by ring

lemma rpow_bound (k m : ℕ) (hkm : k ≤ m) :
    (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m) ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have e : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) + 1) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Real.rpow_add hk, Real.rpow_neg_one]
    ring
  rw [e]
  apply div_le_div₀ (by positivity) _ hk (by linarith)
  exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by norm_num)

lemma summable_rpow32 : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
  simpa using this

end Erdos985.Analytic.BoundsAux

namespace Erdos985.Analytic

open BoundsAux


end Erdos985.Analytic

end

section





namespace Erdos985.Analytic

open Complex ArithmeticFunction MeasureTheory
open scoped Classical

variable {N : ℕ} [NeZero N]

/-! ### Step C: the bounds -/

theorem norm_zeroTerm_le (x : ℕ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖zeroTerm x ρ‖ ≤ (√(x : ℝ) + 2 + 3 / x) / ‖ρ * (ρ + 1)‖ :=
  norm_zeroTerm_le' x hx hρ



end Erdos985.Analytic

end

section


/-!
# Numerical inputs for the zero sum at `s = 3/2`
-/

namespace Erdos985.Analytic.ZeroSumAux

open Complex ArithmeticFunction
open scoped Classical


variable {N : ℕ} [NeZero N]




end Erdos985.Analytic.ZeroSumAux

end

section


/-!
# Logarithmic derivative of the functional equation, and the geometry of critical-line zeros
-/

namespace Erdos985.Analytic.ZeroSumAux

open Complex

variable {N : ℕ} [NeZero N]

/-- `−Λ'/Λ(1 − s, χ) = log N + Λ'/Λ(s, χ⁻¹)`. -/
theorem logDeriv_functional_equation {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) {s : ℂ} (hs : DirichletCharacter.completedLFunction χ⁻¹ s ≠ 0) :
    -(deriv (DirichletCharacter.completedLFunction χ) (1 - s)
        / DirichletCharacter.completedLFunction χ (1 - s))
      = (Real.log N : ℂ) + deriv (DirichletCharacter.completedLFunction χ⁻¹) s
          / DirichletCharacter.completedLFunction χ⁻¹ s := by
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hF : HasDerivAt (fun w => DirichletCharacter.completedLFunction χ (1 - w))
      (deriv (DirichletCharacter.completedLFunction χ) (1 - s) * (-1)) s :=
    (DirichletCharacter.differentiable_completedLFunction hχ (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub 1)
  have hP : HasDerivAt (fun w : ℂ => (N : ℂ) ^ (w - 1 / 2))
      ((N : ℂ) ^ (s - 1 / 2) * Complex.log N * 1) s :=
    ((hasDerivAt_id s).sub_const (1 / 2)).const_cpow (Or.inl hN)
  have hG := (hP.mul_const (DirichletCharacter.rootNumber χ)).mul
    (DirichletCharacter.differentiable_completedLFunction hχi s).hasDerivAt
  have hfun : (fun w => DirichletCharacter.completedLFunction χ (1 - w))
      = fun w => (N : ℂ) ^ (w - 1 / 2) * DirichletCharacter.rootNumber χ
          * DirichletCharacter.completedLFunction χ⁻¹ w :=
    funext hprim.completedLFunction_one_sub
  rw [hfun] at hF
  have hd := hF.unique hG
  have hval := hprim.completedLFunction_one_sub s
  have hlog : Complex.log N = (Real.log N : ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg N)]; simp
  have hPne : (N : ℂ) ^ (s - 1 / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hN h.1
  have hε := DirichletCharacter.rootNumber_ne_zero hprim
  rw [hval, ← hlog]
  have : deriv (DirichletCharacter.completedLFunction χ) (1 - s)
      = -((N : ℂ) ^ (s - 1 / 2) * Complex.log N * 1 * DirichletCharacter.rootNumber χ
          * DirichletCharacter.completedLFunction χ⁻¹ s
        + (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ
          * deriv (DirichletCharacter.completedLFunction χ⁻¹) s) := by
    linear_combination (-1 : ℂ) * hd
  rw [this]
  generalize (N : ℂ) ^ (s - 1 / 2) = P at *
  field_simp



end Erdos985.Analytic.ZeroSumAux

end

section





namespace Erdos985.Analytic

open Complex ArithmeticFunction MeasureTheory
open scoped Classical

variable {N : ℕ} [NeZero N]

end Erdos985.Analytic

end

section




/-! # Assembly of Bach's non-principal bound (see `ExplicitFormula/Basic.lean` for the plan) -/

namespace Erdos985.Analytic

open Complex ArithmeticFunction MeasureTheory
open scoped Classical

variable {N : ℕ} [NeZero N]

/-! ### Step D: assembly -/


end Erdos985.Analytic

end

section




/-!
# Zeros and logarithmic derivative of `ξ = xiZeta`
-/

namespace Erdos985.Analytic.PrincipalAux

open Complex

/-- `Λ(s) ≠ 0` for `Re s ≥ 1`. -/
theorem completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  intro h
  apply riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]

theorem xiZeta_one : xiZeta 1 = 1 := by simp [xiZeta]

theorem xiZeta_zero_re_mem {ρ : ℂ} (hρ : xiZeta ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h, xiZeta_zero] at hρ; exact one_ne_zero hρ
  have hρ1 : ρ ≠ 1 := fun h => by rw [h, xiZeta_one] at hρ; exact one_ne_zero hρ
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [xiZeta_eq hρ0 hρ1] at hρ
    rcases mul_eq_zero.mp hρ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hρ0
      · exact absurd (sub_eq_zero.mp h) hρ1
    · exact h
  constructor
  · by_contra h
    push Not at h
    apply completedRiemannZeta_ne_zero_of_one_le_re (s := 1 - ρ) (by simp; linarith)
    rw [completedRiemannZeta_one_sub, hΛ]
  · by_contra h
    push Not at h
    exact completedRiemannZeta_ne_zero_of_one_le_re h hΛ

/-- Every zero of `ξ` has positive multiplicity. -/
theorem xiZeta_order_ne_zero {ρ : ℂ} (hρ : xiZeta ρ = 0) : analyticOrderNatAt xiZeta ρ ≠ 0 := by
  have han : AnalyticOnNhd ℂ xiZeta Set.univ :=
    differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ
  have h0 : analyticOrderAt xiZeta 0 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero.2 (Or.inr (by rw [xiZeta_zero]; exact one_ne_zero)))]
    exact ENat.zero_ne_top
  have htop := han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ ρ) h0
  intro hm
  have := Nat.cast_analyticOrderNatAt htop
  rw [hm, Nat.cast_zero, eq_comm, analyticOrderAt_eq_zero] at this
  rcases this with h | h
  · exact h (han ρ (Set.mem_univ _))
  · exact h hρ

/-- The zero set of `ξ` is countable. -/
theorem countable_xiZeta_zeros : Countable {ρ : ℂ // xiZeta ρ = 0} := by
  have hs := (hadamard_logDeriv differentiable_xiZeta (by rw [xiZeta_zero]; exact one_ne_zero)
    xiZeta_growth).1 1 one_pos
  rw [← Set.countable_univ_iff]
  convert hs.countable_support
  symm
  rw [Function.support_eq_univ]
  intro ρ
  have hm := xiZeta_order_ne_zero ρ.2
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h => (xiZeta_zero_re_mem ρ.2).1.ne' (by simp [h])
  have : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.2 hρ0
  positivity

theorem gammaLogDeriv_one (s : ℂ) :
    gammaLogDeriv (1 : DirichletCharacter ℂ 1) s
      = -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma (s / 2) := by
  simp [gammaLogDeriv, parity]

/-- `ζ'/ζ = ξ'/ξ − 1/s − 1/(s−1) − G` to the right of `Re s = 1`. -/
theorem logDeriv_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s / riemannZeta s
      = deriv xiZeta s / xiZeta s - 1 / s - 1 / (s - 1)
          - gammaLogDeriv (1 : DirichletCharacter ℂ 1) s := by
  have hs0 : 0 < s.re := by linarith
  have hne0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hne1' : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hγ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have hev : xiZeta =ᶠ[nhds s] fun w => w * (w - 1) * (Gammaℝ w * riemannZeta w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 1 < w.re} from hs)] with w hw
    have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; linarith
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    rw [xiZeta_eq hw0 hw1, riemannZeta_def_of_ne_zero hw0,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
  have hp : HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (s - 1) + s * 1) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
  have hd := hp.fun_mul ((StepAAux.hasDerivAt_Gammaℝ hs0).fun_mul
    (differentiableAt_riemannZeta hne1).hasDerivAt)
  rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds, gammaLogDeriv_one]
  field_simp
  ring

end Erdos985.Analytic.PrincipalAux

end

section




/-!
# Bach's principal bound (RH) from Hadamard for `ξ`  — interfaces

`ξ = xiZeta = s(s−1)Λ(s)` with `Λ(s) = Γℝ(s) ζ(s)`; `ζ'/ζ = ξ'/ξ − 1/s − 1/(s−1) − G(s)`, with
`G = gammaLogDeriv` of the (even) character mod 1. Perron at `c = 2` plus Hadamard for `ξ`,
subtracting the value at `s = 2` (so the Hadamard constant cancels), and the residues
`w = ρ` (`perron_residue`), `w = 1` (gives `x/2 − 1 + 1/(2x)`) and `w = 0`
(`perron_residue_zero`, gives `log x − 1 + 1/x`) yield `explicit_formula_zeta`.

Bounds: `Σ_ρ m/|ρ(ρ+1)| ≤ Σ m/|ρ|² = 2 Σ Re(1/ρ) = 2 + γ − log 4π < 1/20` under RH
(the Hadamard constant of `ξ` is `ξ'/ξ(0) = ½ log 4π − 1 − γ/2`, computed from the
functional equation `ξ(s) = ξ(1−s)` and the Laurent expansion `ζ(s) = 1/(s−1) + γ + …`);
`gammaPart + log x ∈ [1 − 3/(2x), 1]`; `ζ'/ζ(2) ∈ [−0.6, 0]`.
Then `|S − x/2| ≤ (√x + 2 + 3/x)/20 + 5/2 ≤ √x/20 + 3`.
-/

namespace Erdos985.Analytic

open Complex ArithmeticFunction MeasureTheory IdentityAux

theorem xiZeta_zero_re_mem {ρ : ℂ} (hρ : xiZeta ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 :=
  PrincipalAux.xiZeta_zero_re_mem hρ

/-- The weighted explicit formula for `ζ`. -/
theorem explicit_formula_zeta (x : ℕ) (hx : 1 ≤ x) :
    (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, (analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ)
        + gammaPart (1 : DirichletCharacter ℂ 1) x
        + ((x : ℂ) / 2 + (Real.log x : ℂ) - 7 / 2 + 3 / (x : ℂ))
        - (1 - 1 / (x : ℂ)) * (deriv riemannZeta 2 / riemannZeta 2) := by
  classical
  set G := gammaLogDeriv (1 : DirichletCharacter ℂ 1) with hG
  set D : ℂ → ℂ := fun z => deriv xiZeta z / xiZeta z with hD
  set m : {ρ : ℂ // xiZeta ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt xiZeta ρ : ℂ) with hm
  set c2 : ℂ := deriv riemannZeta 2 / riemannZeta 2 with hc2
  have := PrincipalAux.countable_xiZeta_zeros
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hsre : ∀ t : ℝ, ((2 : ℂ) + t * I).re = 2 := fun t => by simp
  have hs_cont : Continuous fun t : ℝ => (2 : ℂ) + t * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hΛd : Differentiable ℂ xiZeta := differentiable_xiZeta
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → xiZeta z ≠ 0 := fun z hz h => by
    linarith [(xiZeta_zero_re_mem h).2]
  /- Hadamard -/
  obtain ⟨hsum_ε, b, hb⟩ := hadamard_logDeriv hΛd (by rw [xiZeta_zero]; exact one_ne_zero)
    xiZeta_growth
  have hzre : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0}, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    fun ρ => xiZeta_zero_re_mem ρ.2
  /- The family of zero terms. -/
  let F : {ρ : ℂ // xiZeta ρ = 0} → ℝ → ℂ := fun ρ t => m ρ * pairTerm x ρ t
  have hF_int : ∀ ρ, Integrable (F ρ) := fun ρ =>
    (integrable_pairTerm hx0 (by linarith [hzre ρ])).const_mul _
  obtain ⟨C, hC0, hC⟩ := integral_norm_pairTerm_le
  have hF_sum : Summable fun ρ => ∫ t, ‖F ρ t‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun ρ => ?_) ((hsum_ε (1 / 2) (by norm_num)).mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    have hρ0 : (ρ : ℂ) ≠ 0 := fun h => (hzre ρ).1.ne' (by simp [h])
    simp only [F, m, norm_mul, Complex.norm_natCast, integral_const_mul]
    calc (analyticOrderNatAt xiZeta ρ : ℝ) * ∫ t, ‖pairTerm x ρ t‖
        ≤ (analyticOrderNatAt xiZeta ρ : ℝ) *
            (C * (x : ℝ) ^ (2 : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC x hx0 ρ (hzre ρ).2 hρ0) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hF_hasSum : ∀ t : ℝ, HasSum (fun ρ => F ρ t) ((D ((2 : ℂ) + t * I) - D 2) * kern x t) := by
    intro t
    obtain ⟨h1s, h1e⟩ := hb ((2 : ℂ) + t * I) (hΛne _ (by rw [hsre]; norm_num))
    obtain ⟨h2s, h2e⟩ := hb 2 (hΛne _ (by norm_num))
    have := (h1s.hasSum.sub h2s.hasSum).mul_right (kern x t)
    convert this using 1
    · funext ρ
      simp only [F, m, pairTerm]
      ring
    · simp only [hD]
      rw [h1e, h2e]
      ring
  have hD_cont : Continuous fun t : ℝ => D ((2 : ℂ) + t * I) := by
    have hcd : Continuous (deriv xiZeta) := (hΛd.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hcd.comp hs_cont).div (hΛd.continuous.comp hs_cont)
      (fun t => hΛne _ (by simp))
  have hF1_int : Integrable fun t : ℝ => (D ((2 : ℂ) + t * I) - D 2) * kern x t :=
    integrable_of_hasSum
      ((hD_cont.sub continuous_const).aestronglyMeasurable.mul (integrable_kern hx0).1)
      hF_int hF_sum hF_hasSum
  have hF1_integral : ∫ t : ℝ, (D ((2 : ℂ) + t * I) - D 2) * kern x t
      = ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, m ρ * (-(2 * Real.pi) * zeroTerm x ρ) := by
    rw [show (fun t : ℝ => (D ((2 : ℂ) + t * I) - D 2) * kern x t)
        = fun t => ∑' ρ, F ρ t from funext fun t => (hF_hasSum t).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun ρ => ?_
    have hρ0 : (ρ : ℂ) ≠ 0 := fun h => (hzre ρ).1.ne' (by simp [h])
    have hρ1 : (ρ : ℂ) ≠ -1 := fun h => by
      have := (hzre ρ).1; rw [h] at this; norm_num at this
    simp only [F]
    rw [integral_const_mul, integral_pairTerm x hx (by linarith [hzre ρ]) hρ0 hρ1]
  /- Perron. -/
  set a : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) with ha
  have ha_sum : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := by
    have hs := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
    refine hs.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, a]
  have hP := PerronKernel.perron_weighted a 2 two_pos ha_sum x hx
  simp only [ofReal_ofNat] at hP
  have hLS : ∀ z : ℂ, 1 < z.re → LSeries a z = -(D z - 1 / z - 1 / (z - 1) - G z) := fun z hz => by
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
    change LSeries a z = _ at h1
    rw [h1, neg_div, PrincipalAux.logDeriv_riemannZeta_eq hz]
  have hc2' : c2 = D 2 - 1 / 2 - 1 / (2 - 1) - G 2 :=
    PrincipalAux.logDeriv_riemannZeta_eq (by norm_num)
  set H : ℝ → ℂ := fun t => LSeries a ((2 : ℂ) + t * I) * (x : ℂ) ^ ((2 : ℂ) + t * I)
    / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) with hH
  have hH_eq : ∀ t : ℝ, H t = LSeries a ((2 : ℂ) + t * I) * kern x t := fun t => by
    simp only [hH, kern, ofReal_natCast]
    ring
  have hH_int : Integrable H := by
    have hab : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) := by
      refine lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le
        (LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by norm_num))) ?_
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this]
      exact EReal.coe_lt_coe_iff.2 (by norm_num)
    have hcont : Continuous fun t : ℝ => LSeries a ((2 : ℂ) + t * I) :=
      (LSeries_differentiableOn a).continuousOn.comp_continuous hs_cont
        (fun t => by simp only [Set.mem_ofPred_eq, hsre]; exact_mod_cast hab)
    set B := ∑' n, ‖LSeries.term a 2 n‖
    have hbd : ∀ t : ℝ, ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ B := fun t => by
      have hs2 := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
      have heq : (fun n => ‖LSeries.term a ((2 : ℂ) + t * I) n‖)
          = fun n => ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsre]; simp
      calc ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ ∑' n, ‖LSeries.term a ((2 : ℂ) + t * I) n‖ :=
            norm_tsum_le_tsum_norm (by rw [heq]; exact hs2)
        _ = B := by rw [heq]
    have : H = fun t : ℝ => LSeries a ((2 : ℂ) + t * I) * kern x t := funext hH_eq
    rw [this]
    refine Integrable.mono' ((integrable_kern hx0).norm.const_mul B)
      (hcont.aestronglyMeasurable.mul (integrable_kern hx0).1)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _)
  /- The poles at `0` and `1`. -/
  set P0 : ℝ → ℂ := fun t => ((x : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) /
    (((2 : ℂ) + t * I - 0) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) with hP0
  have hP0_int : Integrable P0 := by
    have := perron_residue_integrable (x : ℝ) 2 hx0 two_pos 0 (by simp)
    simp only [ofReal_ofNat] at this
    exact this
  have hP0_integral : ∫ t, P0 t = 2 * Real.pi * ((Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ)) := by
    have h := perron_residue_zero (x : ℝ) 2 hx1 two_pos 0 rfl
    simp only [ofReal_ofNat, ofReal_natCast] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
    simp [hP0]
  have hR1_int : Integrable (resKern x 1) := integrable_resKern hx0 (by norm_num)
  have hR1_integral : ∫ t, resKern x 1 t
      = 2 * Real.pi * ((x : ℂ) ^ (1 : ℂ) / (1 * (1 + 1)) - 1 / 1 + (x : ℂ) ^ (-1 : ℂ) / (1 + 1)) := by
    have h := perron_residue (x : ℝ) 2 hx1 two_pos 1 (by norm_num) one_ne_zero (by norm_num)
    simp only [ofReal_ofNat, ofReal_natCast] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
    simp [resKern]
  /- Decomposition of the gamma part. -/
  have hF2 : (fun t : ℝ => (G ((2 : ℂ) + t * I) - G 2) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))
      = fun t : ℝ => H t + (D ((2 : ℂ) + t * I) - D 2) * kern x t - P0 t - resKern x 1 t
          + (c2 + 3 / 2) * kern x t := by
    funext t
    have hz : 1 < ((2 : ℂ) + t * I).re := by rw [hsre]; norm_num
    have h0 := line_ne_zero' t
    have h1 := line_add_one_ne_zero' t
    have h2 := line_sub_ne_zero' (ρ := 1) (by norm_num) t
    rw [hH_eq, hLS _ hz, hc2']
    simp only [kern, resKern, hP0, ofReal_natCast, sub_zero]
    field_simp
    ring
  have hgamma : gammaPart (1 : DirichletCharacter ℂ 1) x = (1 / (2 * Real.pi) : ℂ) *
      ((∫ t, H t) + (∫ t : ℝ, (D ((2 : ℂ) + t * I) - D 2) * kern x t)
        - (∫ t, P0 t) - (∫ t, resKern x 1 t) + (c2 + 3 / 2) * ∫ t, kern x t) := by
    unfold gammaPart
    rw [← hG, hF2, integral_add _ ((integrable_kern hx0).const_mul _),
      integral_sub _ hR1_int, integral_sub _ hP0_int, integral_add hH_int hF1_int,
      integral_const_mul]
    · exact hH_int.add hF1_int
    · exact (hH_int.add hF1_int).sub hP0_int
    · exact ((hH_int.add hF1_int).sub hP0_int).sub hR1_int
  /- Assemble. -/
  have hbach : (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = ∑ n ∈ Finset.Ioo 0 x, a n * (1 - (n : ℂ) / x) := by
    push_cast
    symm
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · rw [Finset.mem_Ioo] at hn; rw [Finset.mem_range]; omega
    · have : n = 0 := by rw [Finset.mem_Ioo] at hn'; rw [Finset.mem_range] at hn; omega
      subst this
      simp [a]
  have hbach' : (((∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (1 / (2 * Real.pi) : ℂ) * ∫ t, H t := by
    rw [hbach, hP]
  have hK := integral_kern hx1
  have htsum : ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, m ρ * (-(2 * Real.pi) * zeroTerm x ρ)
      = -(2 * Real.pi) * ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, m ρ * zeroTerm x ρ := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  rw [hgamma, hbach', hF1_integral, htsum, hK, hP0_integral, hR1_integral]
  simp only [ofReal_natCast, cpow_one, cpow_neg_one]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  field_simp
  ring

end Erdos985.Analytic

end

section



/-!
# The gamma part for the character mod 1, and `ζ'/ζ(2)`
-/

open Complex MeasureTheory Filter Topology ArithmeticFunction

namespace Erdos985.Analytic.PrincipalAux

open BoundsAux

/-- Refinement of `tsum_tau_bound` for `a = 0`: `Σ_k tau x (2k) + log x ∈ [1 − 3/(2x), 1]`. -/
theorem tsum_tau_even_bound (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun k : ℕ => tau x (2 * k)) ∧
      1 - 3 / (2 * x) ≤ ∑' k : ℕ, tau x (2 * k) + Real.log x ∧
      ∑' k : ℕ, tau x (2 * k) + Real.log x ≤ 1 := by
  have hup : ∀ k : ℕ, tau x (2 * (k + 1)) ≤
      (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := fun k =>
    tau_le_even x hx k
  have hlo : ∀ k : ℕ, -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ tau x (2 * (k + 1)) :=
    fun k => tau_ge x hx k (2 * (k + 1)) le_rfl
  have hS : Summable (fun k : ℕ => tau x (2 * k)) := by
    simpa using (tsum_tau_bound x hx 0 (by norm_num)).1
  have hg : Summable (fun k : ℕ => tau x (2 * (k + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => tau x (2 * k)) 1).mpr hS
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have hle : ∑' k : ℕ, tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 := by
    have := Summable.tsum_le_tsum hup hg (hasSum_u.summable.mul_left _)
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  have hge : -(1 / 2) ≤ ∑' k : ℕ, tau x (2 * (k + 1)) := by
    have := Summable.tsum_le_tsum hlo (hasSum_u.summable.mul_left _) hg
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  have h0 : tau x (2 * 0) = (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x) := by simp [tau]
  rw [h0]
  have e : 3 / (2 * x) = 3 / 2 * (1 / x) := by field_simp
  rw [e]
  constructor <;> linarith

/-- `gammaPart χ x = Σ_k tau x (2k + a)`. -/
theorem gammaPart_eq_tsum_tau {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℕ)
    (hx : 1 ≤ x) :
    gammaPart χ x = ((∑' k : ℕ, tau x (2 * k + parity χ) : ℝ) : ℂ) := by
  obtain ⟨C, hC0, hC⟩ := perron_pair_integral_norm_le (δ := 1) (θ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hsum : ∀ t : ℝ, (gammaLogDeriv χ (2 + t * I) - gammaLogDeriv χ 2) *
      (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      ∑' k : ℕ, gTerm x (2 * k + parity χ) t := by
    intro t
    have hs : 1 < ((2 : ℂ) + t * I).re := by simp
    exact (((hasSum_gammaLogDeriv χ hs).mul_right _).div_const _).tsum_eq.symm
  have hnorm : ∀ m : ℕ, ∫ t, ‖gTerm x m t‖ ≤
      C * (x : ℝ) ^ (2 : ℝ) * ((1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m)) := by
    intro m
    obtain ⟨hQi, hQb⟩ := hC x 2 hx0 two_pos (-(m : ℂ)) (by
      simp only [neg_re, natCast_re]; norm_num; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    simp only [ofReal_natCast, ofReal_ofNat, norm_neg, Complex.norm_natCast] at hQi hQb
    calc ∫ t : ℝ, ‖gTerm x m t‖ ≤ ∫ t : ℝ, 1 / (2 + (m : ℝ)) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ :=
          integral_mono (integrable_gTerm x hx m).norm (hQi.norm.const_mul _)
            (fun t => norm_gTerm_le x m t)
      _ = 1 / (2 + (m : ℝ)) * ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := integral_const_mul _ _
      _ ≤ 1 / (2 + (m : ℝ)) * (C * (x : ℝ) ^ (2 : ℝ) * (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hsumm : Summable (fun k : ℕ => ∫ t, ‖gTerm x (2 * k + parity χ) t‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _))
      (fun k => (hnorm _).trans ?_) (summable_rpow32.mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    gcongr
    exact rpow_bound k _ (by omega)
  have hgp : gammaPart χ x = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, ∑' k : ℕ, gTerm x (2 * k + parity χ) t := by
    unfold gammaPart
    congr 1
    congr 1
    funext t
    exact hsum t
  rw [hgp, ← integral_tsum_of_summable_integral_norm (fun k => integrable_gTerm x hx _) hsumm,
    ← tsum_mul_left]
  simp_rw [integral_gTerm x hx]
  rw [← Complex.ofReal_tsum]

lemma parity_one : parity (1 : DirichletCharacter ℂ 1) = 0 := by
  simp [parity, DirichletCharacter.Even]

theorem gammaPart_one_bound' (x : ℕ) (hx : 1 ≤ x) :
    (gammaPart (1 : DirichletCharacter ℂ 1) x).im = 0 ∧
    1 - 3 / (2 * (x : ℝ)) ≤ (gammaPart (1 : DirichletCharacter ℂ 1) x).re + Real.log x ∧
    (gammaPart (1 : DirichletCharacter ℂ 1) x).re + Real.log x ≤ 1 := by
  rw [gammaPart_eq_tsum_tau _ x hx, parity_one]
  simp only [add_zero, Complex.ofReal_im, Complex.ofReal_re, true_and]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact (tsum_tau_even_bound x hx1).2

theorem logDeriv_zeta_two_bound' :
    (deriv riemannZeta 2 / riemannZeta 2).im = 0 ∧
    -0.6 ≤ (deriv riemannZeta 2 / riemannZeta 2).re ∧
      (deriv riemannZeta 2 / riemannZeta 2).re ≤ 0 := by
  have key := LSeries_vonMangoldt_eq_deriv_riemannZeta_div re2
  have e : deriv riemannZeta 2 / riemannZeta 2
      = -((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [← lseries_eq2 (fun n => (Λ n : ℝ)), key]; ring
  rw [e]
  simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.neg_re, Complex.ofReal_re,
    true_and]
  have hS := S2_le
  have h0 : 0 ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 :=
    tsum_nonneg fun n => div_nonneg vonMangoldt_nonneg (by positivity)
  constructor <;> linarith

end Erdos985.Analytic.PrincipalAux

end

section


/-!
# Numerical inputs: `γ < 0.5774`, `log π > 1.144`
-/

open Real Filter Topology

namespace Erdos985.Analytic.PrincipalAux

/-- `log (1 + 1/a) ≥ 2y + 2y³/3` with `y = 1/(2a+1)`, first two terms of the artanh series. -/
lemma log_one_add_inv_ge {a : ℝ} (ha : 0 < a) :
    2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 ≤ log (1 + a⁻¹) := by
  have h := hasSum_log_one_add_inv ha
  have hle := sum_le_hasSum (Finset.range 2) (fun k _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle
  norm_num at hle
  simpa [one_div, inv_pow] using hle

lemma step_ineq {a : ℝ} (ha : 0 < a) :
    1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2)
      ≤ log (1 + a⁻¹) := by
  refine le_trans ?_ (log_one_add_inv_ge ha)
  rw [← sub_nonneg]
  have e : 2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 -
      (1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2))
      = (4 * a ^ 2 + 2 * a + 1) * (4 * a ^ 2 + 6 * a + 3) /
        (24 * a ^ 2 * (a + 1) ^ 2 * (2 * a + 1) ^ 3) := by
    field_simp
    ring
  rw [e]
  positivity

/-- `H_n − log n − 1/(2n) + 1/(8n²)`, shifted to start at `n = 1`. -/
noncomputable def emSeqU (m : ℕ) : ℝ :=
  (harmonic (m + 1) : ℝ) - log ((m + 1 : ℕ) : ℝ) - (1 / 2) / ((m + 1 : ℕ) : ℝ)
    + (1 / 8) / ((m + 1 : ℕ) : ℝ) ^ 2

lemma emSeqU_anti : Antitone emSeqU := by
  refine antitone_nat_of_succ_le (fun m => ?_)
  have ha : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have key := step_ineq ha
  have hlog : log (((m + 1 + 1 : ℕ) : ℝ)) =
      log ((m + 1 : ℕ) : ℝ) + log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) := by
    rw [← log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
    push_cast
    ring
  simp only [emSeqU]
  rw [hlog, harmonic_succ (m + 1)]
  push_cast at key ⊢
  have : (1 : ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1 + 1)) + 1 / (8 * (m + 1 + 1) ^ 2)
      - 1 / (8 * (m + 1) ^ 2) =
      ((m : ℝ) + 1 + 1)⁻¹ + 1 / 2 / (m + 1) - 1 / 2 / (m + 1 + 1)
        + 1 / 8 / (m + 1 + 1) ^ 2 - 1 / 8 / (m + 1) ^ 2 := by
    field_simp; ring
  linarith

lemma tendsto_emSeqU : Tendsto emSeqU atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - (1 / 2) / n + (1 / 8) / (n : ℝ) ^ 2)
      atTop (𝓝 (eulerMascheroniConstant - 0 + 0)) := by
    refine (tendsto_harmonic_sub_log.sub (tendsto_const_div_atTop_nhds_zero_nat _)).add ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 8 : ℝ)).comp
      (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num))
    refine this.congr (fun n => ?_)
    simp
  rw [sub_zero, add_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).mpr h1

lemma le_emSeqU (m : ℕ) : eulerMascheroniConstant ≤ emSeqU m :=
  emSeqU_anti.le_of_tendsto tendsto_emSeqU m

lemma eulerMascheroniConstant_lt' : eulerMascheroniConstant < 0.5774 := by
  refine lt_of_le_of_lt (le_emSeqU 15) ?_
  have hH : (harmonic 16 : ℝ) = 2436559 / 720720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hl : log ((16 : ℕ) : ℝ) = 4 * log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  simp only [emSeqU]
  norm_num only [Nat.reduceAdd] at hH hl ⊢
  rw [hH, hl]
  linarith [log_two_gt_d9]

lemma log_pi_gt' : (1.144 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1 : Real.exp 1.144 = Real.exp 1 * Real.exp 0.144 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_bound' (x := 0.144) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h2
  rw [h1]
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.pi_gt_d4
  have h5 : 0 < Real.exp 0.144 := Real.exp_pos _
  nlinarith

/-- `2 + γ − log 4π < 1/20`. -/
lemma two_add_gamma_sub_log_lt : 2 + eulerMascheroniConstant - Real.log (4 * Real.pi) < 1 / 20 := by
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := eulerMascheroniConstant_lt'
  have := log_pi_gt'
  have := log_two_gt_d9
  push_cast
  linarith

end Erdos985.Analytic.PrincipalAux

end

section





/-!
# RH for `ξ` from GRH, and the zero sum `Σ m/|ρ(ρ+1)| ≤ 2 + γ − log 4π < 1/20`
-/

open Complex

namespace Erdos985.Analytic.PrincipalAux



theorem xiZeta_one_sub (s : ℂ) : xiZeta (1 - s) = xiZeta s := by
  simp only [xiZeta, completedRiemannZeta₀_one_sub]
  ring

theorem hasDerivAt_xiZeta (s : ℂ) :
    HasDerivAt xiZeta ((1 * (s - 1) + s * 1) * completedRiemannZeta₀ s
      + s * (s - 1) * deriv completedRiemannZeta₀ s) s := by
  have h := (((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).mul
    (differentiable_completedZeta₀ s).hasDerivAt).add_const 1
  exact h

theorem deriv_xiZeta_zero : deriv xiZeta 0 = -completedRiemannZeta₀ 0 := by
  rw [(hasDerivAt_xiZeta 0).deriv]; ring

theorem deriv_xiZeta_one : deriv xiZeta 1 = completedRiemannZeta₀ 1 := by
  rw [(hasDerivAt_xiZeta 1).deriv]; ring

/-- Under GRH, `ξ` has no zeros with `Re s > 1/2`. -/
theorem xiZeta_ne_zero_of_half_lt (hGRH : DirichletLNonvanishingRightOfHalf) {s : ℂ}
    (hs : 1 / 2 < s.re) : xiZeta s ≠ 0 := by
  intro h
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; rw [xiZeta_one] at h; norm_num at h
  rw [xiZeta_eq hs0 hs1] at h
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hΛ : completedRiemannZeta s = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hs0
      · exact absurd h hs1'
    · exact h
  have hζ : riemannZeta s = 0 := by rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div]
  have := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  rw [DirichletCharacter.LFunction_modOne_eq] at this
  exact this hζ

theorem xiZeta_zero_re' (hGRH : DirichletLNonvanishingRightOfHalf) {ρ : ℂ} (hρ : xiZeta ρ = 0) :
    ρ.re = 1 / 2 := by
  have h1 : ¬ 1 / 2 < ρ.re := fun h => xiZeta_ne_zero_of_half_lt hGRH h hρ
  have h2 : ¬ 1 / 2 < (1 - ρ).re := fun h =>
    xiZeta_ne_zero_of_half_lt hGRH h (by rw [xiZeta_one_sub]; exact hρ)
  simp only [sub_re, one_re] at h2
  linarith

/-- For `Re ρ = 1/2`: `Re (1/(1−ρ) + 1/ρ) = 1/|ρ|²` and `1/|ρ(ρ+1)| ≤` that. -/
theorem inv_norm_mul_le_re {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    1 / ‖ρ * (ρ + 1)‖ ≤ (1 / (1 - ρ) + 1 / ρ).re := by
  obtain ⟨a, γ⟩ := ρ
  simp only at hρ
  subst hρ
  have hre : (1 / (1 - (⟨1 / 2, γ⟩ : ℂ)) + 1 / ⟨1 / 2, γ⟩).re = 1 / (1 / 4 + γ ^ 2) := by
    simp [normSq_apply]
    field_simp
    ring
  rw [hre]
  set t := ‖(⟨1 / 2, γ⟩ : ℂ) * (⟨1 / 2, γ⟩ + 1)‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hsq : t ^ 2 = (1 / 4 + γ ^ 2) * (9 / 4 + γ ^ 2) := by
    rw [ht, ← normSq_eq_norm_sq, normSq_mul]
    simp [normSq_apply]
    ring
  have hpos : 0 < 1 / 4 + γ ^ 2 := by positivity
  have hlow : 1 / 4 + γ ^ 2 ≤ t := by
    have h1 : (1 / 4 + γ ^ 2) ^ 2 ≤ t ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg γ]
    nlinarith [sq_nonneg γ]
  exact one_div_le_one_div_of_le hpos hlow

theorem re_two_completedRiemannZeta₀_one :
    (2 * completedRiemannZeta₀ 1).re = 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  rw [completedRiemannZeta₀_one]
  have e : Complex.log (4 * (Real.pi : ℂ)) = ((Real.log (4 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  rw [e]
  simp
  ring

theorem zeroSum_zeta_le' (hGRH : DirichletLNonvanishingRightOfHalf) :
    Summable (fun ρ : {ρ : ℂ // xiZeta ρ = 0} =>
        (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) ∧
    ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖
      ≤ 1 / 20 := by
  have hx0 : xiZeta 0 ≠ 0 := by rw [xiZeta_zero]; norm_num
  have hx1 : xiZeta 1 ≠ 0 := by rw [xiZeta_one]; norm_num
  obtain ⟨-, b, H⟩ := hadamard_logDeriv differentiable_xiZeta hx0 xiZeta_growth
  obtain ⟨-, e0⟩ := H 0 hx0
  obtain ⟨s1, e1⟩ := H 1 hx1
  have hz : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      (analyticOrderNatAt xiZeta ρ : ℂ) * (1 / (0 - (ρ : ℂ)) + 1 / ρ) = 0 := by
    intro ρ; simp
  simp only [hz, tsum_zero, add_zero, deriv_xiZeta_zero, xiZeta_zero, div_one] at e0
  rw [deriv_xiZeta_one, xiZeta_one, div_one] at e1
  set T := ∑' ρ : {ρ : ℂ // xiZeta ρ = 0},
    (analyticOrderNatAt xiZeta ρ : ℂ) * (1 / (1 - (ρ : ℂ)) + 1 / ρ) with hT
  have hTv : T = 2 * completedRiemannZeta₀ 1 := by
    have h01 : completedRiemannZeta₀ 0 = completedRiemannZeta₀ 1 := by
      rw [← completedRiemannZeta₀_one_sub]; norm_num
    rw [h01] at e0
    linear_combination e0 - e1
  have hre := Complex.reCLM.hasSum s1.hasSum
  rw [← hT, hTv] at hre
  simp only [Complex.reCLM_apply, re_two_completedRiemannZeta₀_one] at hre
  have hcmp : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ ≤
        ((analyticOrderNatAt xiZeta ρ : ℂ) * (1 / (1 - (ρ : ℂ)) + 1 / ρ)).re := by
    intro ρ
    have h := inv_norm_mul_le_re (xiZeta_zero_re' hGRH ρ.2)
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have hnn : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      0 ≤ (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ :=
    fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hS := Summable.of_nonneg_of_le hnn hcmp hre.summable
  refine ⟨hS, ?_⟩
  have hle := hS.tsum_le_tsum hcmp hre.summable
  rw [hre.tsum_eq] at hle
  linarith [two_add_gamma_sub_log_lt]

end Erdos985.Analytic.PrincipalAux

end

section





/-!
# Bach's principal bound (RH) from Hadamard for `ξ`  — interfaces

`ξ = xiZeta = s(s−1)Λ(s)` with `Λ(s) = Γℝ(s) ζ(s)`; `ζ'/ζ = ξ'/ξ − 1/s − 1/(s−1) − G(s)`, with
`G = gammaLogDeriv` of the (even) character mod 1. Perron at `c = 2` plus Hadamard for `ξ`,
subtracting the value at `s = 2` (so the Hadamard constant cancels), and the residues
`w = ρ` (`perron_residue`), `w = 1` (gives `x/2 − 1 + 1/(2x)`) and `w = 0`
(`perron_residue_zero`, gives `log x − 1 + 1/x`) yield `explicit_formula_zeta`.

Bounds: `Σ_ρ m/|ρ(ρ+1)| ≤ Σ m/|ρ|² = 2 Σ Re(1/ρ) = 2 + γ − log 4π < 1/20` under RH
(the Hadamard constant of `ξ` is `ξ'/ξ(0) = ½ log 4π − 1 − γ/2`, computed from the
functional equation `ξ(s) = ξ(1−s)` and the Laurent expansion `ζ(s) = 1/(s−1) + γ + …`);
`gammaPart + log x ∈ [1 − 3/(2x), 1]`; `ζ'/ζ(2) ∈ [−0.6, 0]`.
Then `|S − x/2| ≤ (√x + 2 + 3/x)/20 + 5/2 ≤ √x/20 + 3`.
-/

namespace Erdos985.Analytic

open Complex ArithmeticFunction

/-- RH, i.e. GRH for the character mod 1: every zero of `ξ` lies on `Re s = 1/2`. -/
theorem xiZeta_zero_re (hGRH : DirichletLNonvanishingRightOfHalf) {ρ : ℂ} (hρ : xiZeta ρ = 0) :
    ρ.re = 1 / 2 := by
  exact PrincipalAux.xiZeta_zero_re' hGRH hρ

/-- Under RH, `Σ_ρ m/|ρ(ρ+1)| ≤ 2 + γ − log 4π < 1/20`. -/
theorem zeroSum_zeta_le (hGRH : DirichletLNonvanishingRightOfHalf) :
    Summable (fun ρ : {ρ : ℂ // xiZeta ρ = 0} =>
        (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) ∧
    ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖
      ≤ 1 / 20 := by
  exact PrincipalAux.zeroSum_zeta_le' hGRH

/-- The gamma part for an even character nearly cancels `log x`. -/
theorem gammaPart_one_bound (x : ℕ) (hx : 1 ≤ x) :
    (gammaPart (1 : DirichletCharacter ℂ 1) x).im = 0 ∧
    1 - 3 / (2 * (x : ℝ)) ≤ (gammaPart (1 : DirichletCharacter ℂ 1) x).re + Real.log x ∧
    (gammaPart (1 : DirichletCharacter ℂ 1) x).re + Real.log x ≤ 1 := by
  exact PrincipalAux.gammaPart_one_bound' x hx

/-- `ζ'/ζ(2) = −Σ Λ(n)/n² ∈ [−0.6, 0]`. -/
theorem logDeriv_zeta_two_bound :
    (deriv riemannZeta 2 / riemannZeta 2).im = 0 ∧
    -0.6 ≤ (deriv riemannZeta 2 / riemannZeta 2).re ∧ (deriv riemannZeta 2 / riemannZeta 2).re ≤ 0 := by
  exact PrincipalAux.logDeriv_zeta_two_bound'

end Erdos985.Analytic

end

section



/-! # Assembly of Bach's principal bound -/

namespace Erdos985.Analytic

open Complex ArithmeticFunction

/-- MTT Lemma 1, principal part: the statement of `Erdos985.bach_principal`. -/
theorem bach_principal_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) (x : ℕ) (hx : 1 ≤ x) :
    |∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) - x / 2| ≤ √x / 20 + 3 := by
  set S : ℝ := ∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x)
  set Z : ℂ := ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, (analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ
  set Γp := gammaPart (1 : DirichletCharacter ℂ 1) x
  set L2 := deriv riemannZeta 2 / riemannZeta 2
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hid := explicit_formula_zeta x hx
  -- real parts
  have hre : S = Z.re + Γp.re + ((x : ℝ) / 2 + Real.log x - 7 / 2 + 3 / x)
      - (1 - 1 / (x : ℝ)) * L2.re := by
    have := congrArg Complex.re hid
    simp only [Complex.ofReal_re] at this
    refine this.trans ?_
    have hL2 : L2.im = 0 := (logDeriv_zeta_two_bound).1
    have e1 : (1 - 1 / (x : ℂ)) = ((1 - 1 / (x : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((x : ℂ) / 2 + (Real.log x : ℂ) - 7 / 2 + 3 / (x : ℂ))
        = (((x : ℝ) / 2 + Real.log x - 7 / 2 + 3 / x : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul]
  -- zero part
  obtain ⟨hsum, hZ⟩ := zeroSum_zeta_le hGRH
  set A : ℝ := √(x : ℝ) + 2 + 3 / x
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      ‖(analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ‖
        ≤ A * ((analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) := by
    intro ρ
    rw [norm_mul, Complex.norm_natCast]
    have h := norm_zeroTerm_le x hx (xiZeta_zero_re hGRH ρ.2)
    calc (analyticOrderNatAt xiZeta ρ : ℝ) * ‖zeroTerm x ρ‖
        ≤ (analyticOrderNatAt xiZeta ρ : ℝ) * (A / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hsumA := hsum.mul_left A
  have hs : Summable fun ρ : {ρ : ℂ // xiZeta ρ = 0} =>
      ‖(analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumA
  have hZn : ‖Z‖ ≤ A * (1 / 20) := by
    calc ‖Z‖ ≤ ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, ‖(analyticOrderNatAt xiZeta ρ : ℂ) * zeroTerm x ρ‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' ρ : {ρ : ℂ // xiZeta ρ = 0},
            A * ((analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖) :=
          hs.tsum_le_tsum hterm hsumA
      _ = A * ∑' ρ : {ρ : ℂ // xiZeta ρ = 0},
            (analyticOrderNatAt xiZeta ρ : ℝ) / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := tsum_mul_left
      _ ≤ A * (1 / 20) := mul_le_mul_of_nonneg_left hZ hA0
  have hZre : |Z.re| ≤ A * (1 / 20) := (Complex.abs_re_le_norm Z).trans hZn
  -- the other terms
  obtain ⟨-, hg1, hg2⟩ := gammaPart_one_bound x hx
  obtain ⟨-, hl1, hl2⟩ := logDeriv_zeta_two_bound
  have hf0 : 0 ≤ 1 - 1 / (x : ℝ) := by
    have : 1 / (x : ℝ) ≤ 1 := by rw [div_le_one hx0]; exact hxR
    linarith
  have hf1 : 1 - 1 / (x : ℝ) ≤ 1 := by
    have : 0 < 1 / (x : ℝ) := by positivity
    linarith
  have h3x : 3 / (x : ℝ) ≤ 3 := by rw [div_le_iff₀ hx0]; linarith
  have h3x0 : 0 ≤ 3 / (x : ℝ) := by positivity
  have hfl1 : (1 - 1 / (x : ℝ)) * L2.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf0 hl2
  have hfl2 : -0.6 ≤ (1 - 1 / (x : ℝ)) * L2.re := by nlinarith
  have hT1 : -(5 / 2) ≤ Γp.re + Real.log x - 7 / 2 + 3 / x - (1 - 1 / (x : ℝ)) * L2.re := by
    have : 3 / (2 * (x : ℝ)) ≤ 3 / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith
    linarith
  have hT2 : Γp.re + Real.log x - 7 / 2 + 3 / x - (1 - 1 / (x : ℝ)) * L2.re ≤ 5 / 2 := by
    linarith
  have hkey : S - x / 2 = Z.re + (Γp.re + Real.log x - 7 / 2 + 3 / x
      - (1 - 1 / (x : ℝ)) * L2.re) := by rw [hre]; ring
  rw [hkey]
  have hA : A * (1 / 20) ≤ √x / 20 + 1 / 4 := by simp only [A]; linarith
  calc |Z.re + _| ≤ |Z.re| + |Γp.re + Real.log x - 7 / 2 + 3 / x - (1 - 1 / (x : ℝ)) * L2.re| :=
        abs_add_le _ _
    _ ≤ (√x / 20 + 1 / 4) + 5 / 2 := add_le_add (hZre.trans hA) (abs_le.2 ⟨hT1, hT2⟩)
    _ ≤ √x / 20 + 3 := by linarith

end Erdos985.Analytic

end

section



/-!
# Shared definitions for the LLS explicit-formula lemmas

`χ` is a Dirichlet character mod `N`; in the lemmas it is primitive and non-trivial. Mathlib's
`completedLFunction χ` carries no conductor factor, so `D χ (1 − s) = −log N − D χ⁻¹ s`
(`Erdos985.Analytic.ZeroSumAux.logDeriv_functional_equation`).

* `D χ s = Λ'/Λ(s, χ)`, the logarithmic derivative of the completed `L`-function.
* `Z2 χ = Σ_ρ m_ρ / |ρ|²` over the zeros of `Λ(s, χ)` with multiplicity. Under GRH this is
  `2 |Re B(χ)|` in the notation of Lamzouri–Li–Soundararajan (`LLS.Z2_eq`).
* `logSum χ x = Σ_{n ≤ x} Λ(n) χ(n) log(x/n)` (LLS's `S(x, χ)`).
* `cesShift χ x = Σ_{n < x} Λ(n) χ(n)/n · (1 − n/x)` (the sum in LLS Lemma 2.3).
-/

namespace LLS

open Complex ArithmeticFunction

variable {N : ℕ} [NeZero N]

/-- `Λ'/Λ(s, χ)` for Mathlib's completed `L`-function. -/
noncomputable def D (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  deriv (DirichletCharacter.completedLFunction χ) s / DirichletCharacter.completedLFunction χ s

/-- `Σ_ρ m_ρ / |ρ|²` over the zeros of the completed `L`-function. -/
noncomputable def Z2 (χ : DirichletCharacter ℂ N) : ℝ :=
  ∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
    (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2

/-- `S(x, χ) = Σ_{n ≤ x} Λ(n) χ(n) log(x/n)`. -/
noncomputable def logSum {M : ℕ} (χ : DirichletCharacter ℂ M) (x : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (x + 1), (Λ n : ℂ) * χ n * (Real.log ((x : ℝ) / n) : ℂ)

/-- `Σ_{n < x} Λ(n) χ(n)/n · (1 − n/x)`. -/
noncomputable def cesShift {M : ℕ} (χ : DirichletCharacter ℂ M) (x : ℕ) : ℂ :=
  ∑ n ∈ Finset.range x, (Λ n : ℂ) * χ n / n * (1 - (n : ℂ) / x)

/-- Upper bound for the gamma-factor term of the log-weighted explicit formula
(LLS's `Ẽ_𝔞(x)`, both parities): `π²/6 − (γ/2) log x`. -/
noncomputable def Etil (x : ℝ) : ℝ := Real.pi ^ 2 / 6 - Real.eulerMascheroniConstant / 2 * Real.log x


end LLS

end

section


/-!
# Definitions for LLS Theorem 1.5 (`L(1, χ)` bounds)

* `l1Sum χ x = Σ_{n ≤ x} Λ(n) χ(n)/(n log n) · log(x/n)/log x` (LLS Lemma 2.5's main sum).
* `l1Sum1 x` is the same sum for the trivial weight `χ = 1`.
* `EshiftLo x`: a lower bound for the gamma part of the shifted Cesàro formula.
-/

namespace LLS

open Complex ArithmeticFunction




end LLS

end

section


/-!
# Perron formulas for the logarithmic kernel `x^s / s²` on `Re s = 2`

* `perron_log`: `(1/2π) ∫ y^s/s² = log y` for `y ≥ 1`, `0` for `0 < y < 1`.
* `perron_lres`: `(1/2π) ∫ x^s/((s − w) s²) = x^w/w² − log x/w − 1/w²` (`x ≥ 1`, `Re w < 2`,
  `w ≠ 0`).
* `perron_cube`: `(1/2π) ∫ x^s/s³ = (log x)²/2` (`x ≥ 1`).
* `perron_log_weighted`: `Σ_{n ≤ N} a(n) log(N/n) = (1/2π) ∫ LSeries a (2+it) N^s/s² dt`.

All are proved by Mellin inversion through erdos-985's `PerronAux.perron_of_mellin` /
`perron_prof`; integrability comes from the erdos-985 kernels `x^s/(s(s+1))` and the bound
`|(s+1)/s| ≤ 3/2` on `Re s = 2`.
-/

namespace LLS.LogAux

open Complex MeasureTheory Set Filter Topology Erdos985.Analytic Erdos985.Analytic.PerronAux


lemma line_ne_zero2 (t : ℝ) : ((2 : ℂ) + t * I) ≠ 0 := line_ne_zero two_pos t

lemma two_le_norm_line (t : ℝ) : (2 : ℝ) ≤ ‖(2 : ℂ) + t * I‖ := by
  have := c_le_norm_line (c := 2) (by norm_num) t
  simpa using this

/-- `|(s+1)/s| ≤ 3/2` on `Re s = 2`. -/
lemma norm_add_one_div_le (t : ℝ) : ‖((2 : ℂ) + t * I + 1) / ((2 : ℂ) + t * I)‖ ≤ 3 / 2 := by
  have h2 := two_le_norm_line t
  have hpos : 0 < ‖(2 : ℂ) + t * I‖ := by linarith
  rw [norm_div, div_le_iff₀ hpos]
  have := norm_add_le ((2 : ℂ) + t * I) 1
  rw [norm_one] at this
  linarith

/-- `|1/s| ≤ 1/2` on `Re s = 2`. -/
lemma norm_inv_line_le (t : ℝ) : ‖((2 : ℂ) + t * I)⁻¹‖ ≤ 1 / 2 := by
  rw [norm_inv]
  have := two_le_norm_line t
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) this

lemma integrable_of_le_mul {f g : ℝ → ℂ} (hg : Integrable g) (hf : Continuous f) (B : ℝ)
    (h : ∀ t, ‖f t‖ ≤ B * ‖g t‖) : Integrable f :=
  (hg.norm.const_mul B).mono' hf.aestronglyMeasurable (ae_of_all _ h)

lemma continuous_line : Continuous fun t : ℝ => (2 : ℂ) + t * I :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

/-- The log kernel `x^s/s²` on `Re s = 2`. -/
noncomputable def lkern (x t : ℝ) : ℂ := (x : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 2

lemma lkern_eq (x t : ℝ) : lkern x t = IdentityAux.kern x t *
    (((2 : ℂ) + t * I + 1) / ((2 : ℂ) + t * I)) := by
  unfold lkern IdentityAux.kern
  have h0 := line_ne_zero2 t
  have h1 := line_add_one_ne_zero (c := 2) two_pos t
  push_cast at h1 ⊢
  field_simp

lemma continuous_lkern {x : ℝ} (hx : 0 < x) : Continuous (lkern x) := by
  unfold lkern
  exact (continuous_cpow_line hx 2 |>.congr fun t => by simp).div (continuous_line.pow 2)
    fun t => pow_ne_zero 2 (line_ne_zero2 t)

lemma integrable_lkern {x : ℝ} (hx : 0 < x) : Integrable (lkern x) := by
  refine integrable_of_le_mul (IdentityAux.integrable_kern hx) (continuous_lkern hx) (3 / 2)
    fun t => ?_
  rw [lkern_eq, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_add_one_div_le t) (norm_nonneg _)

lemma integrable_inv_sq : Integrable fun t : ℝ => 1 / ((2 : ℂ) + t * I) ^ 2 := by
  have := integrable_lkern (x := 1) one_pos
  refine this.congr (ae_of_all _ fun t => ?_)
  simp [lkern]

/-- Perron for the log kernel. -/
theorem perron_log (y : ℝ) (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 2
      = ((if 1 ≤ y then Real.log y else 0 : ℝ) : ℂ) := by
  have key := perron_prof (c := 2) hy (-1) 0 0 0 0 0 0 0 (by simp) (by simp) (by simp)
    (by simp) (by simp) (fun _ => by ring) (F := fun s => 1 / s ^ 2)
    (fun t => by simp only [add_zero, zero_mul]; push_cast; ring)
    (by simpa using integrable_inv_sq)
  have e : (fun t : ℝ => (y : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 2)
      = fun t : ℝ => (y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) * (fun s => 1 / s ^ 2)
          (((2 : ℝ) : ℂ) + t * I) := by
    funext t; push_cast; ring
  rw [e, key, prof]
  split_ifs with h
  · rw [indicator_of_mem (show y⁻¹ ∈ Ioc (0 : ℝ) 1 from ⟨inv_pos.2 hy, inv_le_one_of_one_le₀ h⟩),
      Real.log_inv]
    push_cast
    simp
  · rw [indicator_of_notMem]
    · simp
    · intro hm
      have := hm.2
      rw [inv_le_one₀ hy] at this
      exact h this

lemma integral_lkern {x : ℝ} (hx : 1 ≤ x) :
    ∫ t, lkern x t = 2 * Real.pi * (Real.log x : ℂ) := by
  have h := perron_log x (by linarith)
  rw [if_pos hx] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have : ∫ t, lkern x t = ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 2 := rfl
  rw [this, ← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]

/-- The log kernel with an extra simple pole `w`. -/
noncomputable def lres (x : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - w) * ((2 : ℂ) + t * I) ^ 2)

lemma lres_eq (x : ℝ) (w : ℂ) (hw : w.re < 2) (t : ℝ) : lres x w t =
    (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - w) * ((2 : ℂ) + t * I) *
      ((2 : ℂ) + t * I + 1)) * (((2 : ℂ) + t * I + 1) / ((2 : ℂ) + t * I)) := by
  unfold lres
  have h0 := line_ne_zero2 t
  have h1 := line_add_one_ne_zero (c := 2) two_pos t
  have h2 := line_sub_ne_zero (c := 2) t (w := w) (by simpa using hw)
  push_cast at h1 h2 ⊢
  field_simp

lemma integrable_lres {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : w.re < 2) : Integrable (lres x w) := by
  have hI := integrable_perron_kernel (x := x) (c := 2) hx two_pos (w := w) (by simpa using hw)
  have hc : Continuous (lres x w) := by
    unfold lres
    refine ((continuous_cpow_line hx 2).congr fun t => by simp).div
      ((continuous_line.sub continuous_const).mul (continuous_line.pow 2)) fun t => ?_
    exact mul_ne_zero (by simpa using line_sub_ne_zero (c := 2) t (w := w) (by simpa using hw))
      (pow_ne_zero 2 (line_ne_zero2 t))
  refine integrable_of_le_mul (hI.congr (ae_of_all _ fun t => by push_cast; rfl)) hc (3 / 2)
    fun t => ?_
  rw [lres_eq x w hw, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_add_one_div_le t) (norm_nonneg _)

/-- Residues of `x^s/((s − w)s²)` at `w` and `0`. -/
theorem perron_lres (x : ℝ) (hx : 1 ≤ x) (w : ℂ) (hw : w.re < 2) (hw0 : w ≠ 0) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, lres x w t
      = (x : ℂ) ^ w / w ^ 2 - (Real.log x : ℂ) / w - 1 / w ^ 2 := by
  have hx0 : 0 < x := by linarith
  have key := perron_prof (c := 2) hx0 (1 / w) 0 (1 / w ^ 2) (-1 / w ^ 2) 0 (-w) 0 0
    (by simp) (by simp) (by simp; linarith) (by simp) (by simp)
    (fun _ => by ring) (F := fun s => 1 / ((s - w) * s ^ 2))
    (fun t => by
      have h0 := line_ne_zero2 t
      have h2 := line_sub_ne_zero (c := 2) t (w := w) (by simpa using hw)
      push_cast at h2 ⊢
      simp only [add_zero, ← sub_eq_add_neg]
      field_simp
      ring)
    (by
      have := integrable_lres one_pos hw
      refine this.congr (ae_of_all _ fun t => ?_)
      simp [lres])
  have e : lres x w = fun t : ℝ => (x : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) *
      (fun s => 1 / ((s - w) * s ^ 2)) (((2 : ℝ) : ℂ) + t * I) := by
    funext t; simp [lres, div_eq_mul_inv]
  rw [e, key, prof, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx⟩), inv_ofReal_cpow_neg hx0, Real.log_inv]
  simp only [cpow_zero]
  push_cast
  ring

/-! ### The triple pole: Mellin transform of `log² t` on `(0, 1]` -/

lemma hasMellin_log_sq {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => (Real.log t : ℂ) * ((Real.log t : ℂ) * P 0 t)) s (2 / s ^ 3) := by
  set g : ℝ → ℂ := fun t => (Real.log t : ℂ) * P 0 t with hg
  have hM1 := (hasMellin_log_P 0 (s := 1) (by simp) (by simp)).1
  have hloc : LocallyIntegrableOn g (Ioi 0) := by
    have : IntegrableOn g (Ioi 0) := by
      unfold MellinConvergent at hM1
      refine hM1.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [g]
    exact this.locallyIntegrableOn
  have htop : g =O[atTop] (· ^ (-(s.re + 1))) := by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [g, P, indicator_of_notMem (fun hm : t ∈ Ioc (0:ℝ) 1 => absurd hm.2 (not_le.2 ht))]
  have hbot : g =O[𝓝[>] 0] (· ^ (-(s.re / 2))) := by
    have hl := (isLittleO_log_rpow_nhdsGT_zero (r := -(s.re / 2)) (by linarith)).isBigO
    rw [← Asymptotics.isBigO_norm_left] at hl ⊢
    refine hl.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    simp [g, P, indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩)]
  obtain ⟨hconv, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot
    (by linarith)
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hev : mellin g =ᶠ[𝓝 s] fun z => -1 / z ^ 2 := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [(hasMellin_log_P 0 (s := z) (by simp) (by simpa using hz)).2, add_zero]
  have h2 : HasDerivAt (fun z : ℂ => -1 / z ^ 2) (2 / s ^ 3) s := by
    have h := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).neg
    convert h using 1
    · funext z; simp [div_eq_mul_inv]
    · simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
      field_simp
  have h3 := (h2.congr_of_eventuallyEq hev).unique hder
  have hfe : (fun t : ℝ => Real.log t • g t)
      = fun t => (Real.log t : ℂ) * ((Real.log t : ℂ) * P 0 t) := by
    funext t; simp only [g, Complex.real_smul]
  rw [hfe] at hconv h3
  exact ⟨hconv, h3.symm⟩

lemma continuous_inv_cube : Continuous fun t : ℝ => 1 / ((2 : ℂ) + t * I) ^ 3 := by
  have h : Continuous fun t : ℝ => ((2 : ℂ) + t * I) ^ 3 := continuous_line.pow 3
  simp only [one_div]
  exact h.inv₀ fun t => pow_ne_zero 3 (line_ne_zero2 t)

lemma integrable_inv_cube : Integrable fun t : ℝ => 1 / ((2 : ℂ) + t * I) ^ 3 := by
  refine integrable_of_le_mul (g := fun t : ℝ => 1 / ((2 : ℂ) + t * I) ^ 2) integrable_inv_sq
    continuous_inv_cube (1 / 2) fun t => ?_
  · have e : 1 / ((2 : ℂ) + t * I) ^ 3 = ((2 : ℂ) + t * I)⁻¹ * (1 / ((2 : ℂ) + t * I) ^ 2) := by
      have := line_ne_zero2 t; field_simp
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_inv_line_le t) (norm_nonneg _)

/-- `(1/2π) ∫ x^s/s³ = (log x)²/2` for `x ≥ 1`. -/
theorem perron_cube (x : ℝ) (hx : 1 ≤ x) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (x : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 3
      = (Real.log x : ℂ) ^ 2 / 2 := by
  have hx0 : 0 < x := by linarith
  set f : ℝ → ℂ := fun t => (1 / 2 : ℂ) • ((Real.log t : ℂ) * ((Real.log t : ℂ) * P 0 t))
  have hre : ∀ t : ℝ, (((2 : ℝ) : ℂ) + t * I).re = 2 := fun t => by simp
  have hM : ∀ z : ℂ, 0 < z.re → HasMellin f z (1 / z ^ 3) := fun z hz => by
    have h := hasMellin_log_sq hz
    have k := hasMellin_const_smul h.1 (1 / 2 : ℂ)
    refine ⟨k.1, ?_⟩
    rw [k.2, h.2, smul_eq_mul]; ring
  have hfeq : f = indicator (Ioc 0 1) (fun t : ℝ => (1 / 2 : ℂ) * ((Real.log t : ℂ) *
      (Real.log t : ℂ))) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [f, P, ht]
  have hcont : ContinuousAt f x⁻¹ := by
    rw [hfeq]
    refine continuousAt_indicator_Ioc (inv_pos.2 hx0) ?_ (fun _ => by simp)
    have hl : ContinuousAt (fun u : ℝ => (Real.log u : ℂ)) x⁻¹ :=
      continuous_ofReal.continuousAt.comp (Real.continuousAt_log (inv_pos.2 hx0).ne')
    exact continuousAt_const.mul (hl.mul hl)
  have h := perron_of_mellin (f := f) (F := fun s => 1 / s ^ 3) (c := 2) hx0
    (hM 2 (by simp)).1 (fun t => (hM _ (by rw [hre]; norm_num)).2)
    (by simpa using integrable_inv_cube) hcont
  have e : (fun t : ℝ => (x : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 3)
      = fun t : ℝ => (x : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) * (fun s => 1 / s ^ 3)
          (((2 : ℝ) : ℂ) + t * I) := by
    funext t; push_cast; ring
  rw [e, h, hfeq, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx⟩), Real.log_inv]
  push_cast
  ring

/-! ### The weighted Perron formula with weight `log(N/n)` -/

lemma norm_lkern (y t : ℝ) (hy : 0 < y) :
    ‖lkern y t‖ = y ^ (2 : ℝ) * ‖1 / ((2 : ℂ) + t * I) ^ 2‖ := by
  unfold lkern
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp

lemma term_mul_lkern (a : ℕ → ℂ) (t : ℝ) (N n : ℕ) :
    LSeries.term a ((2 : ℂ) + t * I) n * lkern N t
      = if n = 0 then 0 else a n * lkern ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold lkern
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((2 : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast,
      ofReal_natCast]
    field_simp

theorem perron_log_weighted (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ))
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range (N + 1), a n * (Real.log ((N : ℝ) / n) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((2 : ℂ) + t * I) * lkern N t := by
  set C := ∫ t : ℝ, ‖1 / ((2 : ℂ) + t * I) ^ 2‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hN0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * lkern ((N : ℝ) / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (integrable_lkern (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ (2 : ℝ) * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul]
      simp_rw [norm_lkern _ _ (hpos n hn)]
      rw [integral_const_mul]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left ((N : ℝ) ^ (2 : ℝ) * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((2 : ℂ) + t * I) * lkern N t) = fun t => ∑' n, G n t := by
    funext t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_lkern a t N n
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N : ℝ) / n then Real.log ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      have h := perron_log _ (hpos n hn)
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
      congr 1
      have : ∫ t, lkern ((N : ℝ) / n) t = ∫ t : ℝ, (((N : ℝ) / n : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) /
          ((2 : ℂ) + t * I) ^ 2 := rfl
      rw [this, ← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.range (N + 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hle : 1 ≤ (N : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact_mod_cast (by omega : n ≤ N)
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    field_simp
  · intro n hn
    rw [Finset.mem_range] at hn
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hlt : ¬ 1 ≤ (N : ℝ) / n := by
      rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast (by omega : N < n)
    simp [hlt]

end LLS.LogAux

end

section


/-!
# The gamma-factor term of the log-weighted explicit formula

`G(s) − G(2) = Σ_k (1/(2+m_k) − 1/(s+m_k))`, `m_k = 2k + 𝔞` (erdos-985's digamma series).
Against `x^s/s²` the `m`-th term integrates to `ltau x m`:
`log x/(2+m) − log x/m + (1 − x^{−m})/m²` for `m ≥ 1` (poles at `−m` and `0`), and
`log x/2 − (log x)²/2` for `m = 0` (triple pole at `0`). Summing,
`Re (Γ̃(x) + G(2) log x) ≤ −½ log π · log x + π²/6 − (γ/2) log x`.
-/

namespace LLS.LogAux

open Complex MeasureTheory Erdos985.Analytic Erdos985.Analytic.PerronAux Erdos985.Analytic.BoundsAux

/-- The `m`-th term of the gamma-part integrand for the log kernel. -/
noncomputable def lgTerm (x : ℕ) (m : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 + (m : ℂ)) - 1 / (((2 : ℂ) + t * I) + (m : ℂ))) * lkern x t

lemma lgTerm_eq_gTerm (x m : ℕ) (t : ℝ) :
    lgTerm x m t = gTerm x m t * (((2 : ℂ) + t * I + 1) / ((2 : ℂ) + t * I)) := by
  unfold lgTerm gTerm
  rw [lkern_eq]
  unfold IdentityAux.kern
  push_cast
  ring

lemma continuous_lgTerm {x : ℕ} (hx : 1 ≤ x) (m : ℕ) : Continuous (lgTerm x m) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  unfold lgTerm
  have hne : ∀ t : ℝ, (2 : ℂ) + t * I + m ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h1 : Continuous fun t : ℝ => ((2 : ℂ) + t * I + m) := continuous_line.add continuous_const
  have h2 : Continuous fun t : ℝ => 1 / ((2 : ℂ) + t * I + m) := by
    simp only [one_div]; exact h1.inv₀ hne
  exact (continuous_const.sub h2).mul (continuous_lkern hx0)

lemma integrable_lgTerm {x : ℕ} (hx : 1 ≤ x) (m : ℕ) : Integrable (lgTerm x m) := by
  refine integrable_of_le_mul (integrable_gTerm x hx m) (continuous_lgTerm hx m) (3 / 2)
    fun t => ?_
  rw [lgTerm_eq_gTerm, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_add_one_div_le t) (norm_nonneg _)

/-- The value of `(1/2π) ∫ lgTerm x m`. -/
noncomputable def ltau (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then Real.log x / 2 - Real.log x ^ 2 / 2
  else Real.log x / (2 + m) - Real.log x / m + (1 - 1 / x ^ m) / (m : ℝ) ^ 2

lemma integral_lgTerm {x : ℕ} (hx : 1 ≤ x) (m : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, lgTerm x m t = (ltau x m : ℂ) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hK : (1 / (2 * Real.pi) : ℂ) * ∫ t, lkern x t = (Real.log x : ℂ) := by
    rw [integral_lkern hx1, ← mul_assoc, one_div_mul_cancel hpi, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have e : lgTerm x 0 = fun t => (1 / 2 : ℂ) * lkern x t -
        (x : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 3 := by
      funext t
      unfold lgTerm lkern
      have := line_ne_zero2 t
      rw [show ((0 : ℕ) : ℂ) = 0 by simp, add_zero, add_zero]
      simp only [ofReal_natCast]
      field_simp
    have hc : Integrable fun t : ℝ => (x : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 3 := by
      have : (fun t : ℝ => (x : ℂ) ^ ((2 : ℂ) + t * I) / ((2 : ℂ) + t * I) ^ 3)
          = fun t : ℝ => (2 + t * I : ℂ)⁻¹ * lkern x t := by
        funext t; unfold lkern; have := line_ne_zero2 t; push_cast; field_simp
      rw [this]
      refine integrable_of_le_mul (integrable_lkern hx0) ?_ (1 / 2) fun t => ?_
      · exact (continuous_line.inv₀ line_ne_zero2).mul (continuous_lkern hx0)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_inv_line_le t) (norm_nonneg _)
    have h3 := perron_cube (x : ℝ) hx1
    push_cast at h3
    rw [e, integral_sub ((integrable_lkern hx0).const_mul _) hc, integral_const_mul, mul_sub,
      mul_left_comm, hK, h3]
    simp [ltau]
    ring
  · have hm0 : m ≠ 0 := by omega
    have hw : (-(m : ℂ)).re < 2 := hw_m m
    have hw0 : -(m : ℂ) ≠ 0 := by simpa using hm0
    have e : lgTerm x m = fun t => (1 / (2 + (m : ℂ))) * lkern x t - lres x (-(m : ℂ)) t := by
      funext t
      unfold lgTerm lres
      rw [sub_mul]
      congr 1
      unfold lkern
      have h0 := line_ne_zero2 t
      have h2 : (2 : ℂ) + t * I + m ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
      rw [sub_neg_eq_add]
      field_simp
    have hR := perron_lres (x : ℝ) hx1 _ hw hw0
    rw [e, integral_sub ((integrable_lkern hx0).const_mul _) (integrable_lres hx0 hw),
      integral_const_mul, mul_sub, mul_left_comm, hK, hR]
    simp only [ltau, hm0, ↓reduceIte]
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    have h2m : (2 : ℂ) + m ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    rw [cpow_neg, cpow_natCast]
    push_cast
    field_simp
    ring

lemma integral_norm_lgTerm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ), 1 ≤ x → ∀ m : ℕ, ∫ t, ‖lgTerm x m t‖ ≤
      C * (x : ℝ) ^ (2 : ℝ) * ((1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m)) := by
  obtain ⟨C, hC0, hC⟩ := perron_pair_integral_norm_le (δ := 1) (θ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨3 / 2 * C, by positivity, fun x hx m => ?_⟩
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  obtain ⟨hQi, hQb⟩ := hC x 2 hx0 two_pos (-(m : ℂ)) (by
    simp only [neg_re, natCast_re]; norm_num; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  simp only [ofReal_natCast, ofReal_ofNat, norm_neg, Complex.norm_natCast] at hQi hQb
  have hpt : ∀ t, ‖lgTerm x m t‖ ≤ 3 / 2 * (1 / (2 + (m : ℝ)) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖) := fun t => by
    rw [lgTerm_eq_gTerm, norm_mul, mul_comm]
    exact mul_le_mul (norm_add_one_div_le t) (norm_gTerm_le x m t) (norm_nonneg _) (by norm_num)
  calc ∫ t : ℝ, ‖lgTerm x m t‖ ≤ ∫ t : ℝ, 3 / 2 * (1 / (2 + (m : ℝ)) *
        ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖) :=
        integral_mono (integrable_lgTerm hx m).norm ((hQi.norm.const_mul _).const_mul _) hpt
    _ = 3 / 2 * (1 / (2 + (m : ℝ)) * ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖) := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ 3 / 2 * (1 / (2 + (m : ℝ)) * (C * (x : ℝ) ^ (2 : ℝ) * (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)))) := by
        gcongr
    _ = _ := by ring

variable {N : ℕ} [NeZero N]

/-- The gamma-factor part of the log-weighted explicit formula. -/
noncomputable def lgammaPart (χ : DirichletCharacter ℂ N) (x : ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
    (gammaLogDeriv χ (2 + t * I) - gammaLogDeriv χ 2) * lkern x t

theorem lgammaPart_eq (χ : DirichletCharacter ℂ N) (x : ℕ) (hx : 1 ≤ x) :
    Summable (fun k : ℕ => ltau x (2 * k + parity χ)) ∧
    lgammaPart χ x = ((∑' k : ℕ, ltau x (2 * k + parity χ) : ℝ) : ℂ) := by
  obtain ⟨C, hC0, hC⟩ := integral_norm_lgTerm_le
  have hsum : ∀ t : ℝ, (gammaLogDeriv χ (2 + t * I) - gammaLogDeriv χ 2) * lkern x t =
      ∑' k : ℕ, lgTerm x (2 * k + parity χ) t := by
    intro t
    have hs : 1 < ((2 : ℂ) + t * I).re := by simp
    exact ((hasSum_gammaLogDeriv χ hs).mul_right _).tsum_eq.symm
  have hsumm : Summable (fun k : ℕ => ∫ t, ‖lgTerm x (2 * k + parity χ) t‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _))
      (fun k => (hC x hx _).trans ?_) (summable_rpow32.mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    gcongr
    exact rpow_bound k _ (by omega)
  have hval : lgammaPart χ x = ∑' k : ℕ, (ltau x (2 * k + parity χ) : ℂ) := by
    unfold lgammaPart
    rw [show (fun t : ℝ => (gammaLogDeriv χ (2 + t * I) - gammaLogDeriv χ 2) * lkern x t)
        = fun t => ∑' k : ℕ, lgTerm x (2 * k + parity χ) t from funext hsum,
      ← integral_tsum_of_summable_integral_norm (fun k => integrable_lgTerm hx _) hsumm,
      ← tsum_mul_left]
    simp_rw [integral_lgTerm hx]
  -- summability of the real values
  have hsR : Summable (fun k : ℕ => ltau x (2 * k + parity χ)) := by
    have hs2 : Summable (fun k : ℕ => (1 / (2 * Real.pi) : ℂ) *
        ∫ t, lgTerm x (2 * k + parity χ) t) := by
      refine Summable.of_norm_bounded (hsumm.mul_left (1 / (2 * Real.pi))) fun k => ?_
      rw [norm_mul]
      have : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        simp
      rw [this]
      gcongr
      exact norm_integral_le_integral_norm _
    simp_rw [integral_lgTerm hx] at hs2
    exact (Complex.summable_ofReal).1 hs2
  exact ⟨hsR, by rw [hval, Complex.ofReal_tsum]⟩







end LLS.LogAux

end

section


/-!
# The log-weighted explicit formula (an exact identity)

For `χ` primitive and non-trivial mod `N` and `x ≥ 1`:
`S(x, χ) = −Σ_ρ m_ρ (x^ρ − 1)/ρ² − D(0) log x + (Γ̃(x) + G(2) log x)`.

Proof (as erdos-985's `explicit_formula`, with the kernel `x^s/s²`): Perron on `Re s = 2`,
`−L'/L = −(D − D(2)) + (G − G(2)) − L'/L(2)`, Hadamard for `D − D(2)`, and term-by-term
integration with `perron_lres`; finally `Σ m(1/ρ + 1/(2−ρ)) = D(2) − b`, `b = D(0)`.
-/

namespace LLS.LogAux

open Complex ArithmeticFunction MeasureTheory Erdos985 Erdos985.Analytic
  Erdos985.Analytic.PerronAux Erdos985.Analytic.IdentityAux
open scoped Classical

/-- The paired Hadamard term times the log kernel. -/
noncomputable def lpair (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (1 / ((2 : ℂ) + t * I - ρ) - 1 / (2 - ρ)) * lkern x t

lemma lpair_eq (x : ℝ) (ρ : ℂ) (t : ℝ) :
    lpair x ρ t = pairTerm x ρ t * (((2 : ℂ) + t * I + 1) / ((2 : ℂ) + t * I)) := by
  unfold lpair pairTerm
  rw [lkern_eq]; ring

lemma lpair_eq' (x : ℝ) (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    lpair x ρ t = lres x ρ t - (1 / (2 - ρ)) * lkern x t := by
  unfold lpair lres lkern
  have h0 := line_ne_zero2 t
  have h2 := line_sub_ne_zero' hρ t
  field_simp

lemma integrable_lpair {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) : Integrable (lpair x ρ) := by
  rw [show lpair x ρ = fun t => lres x ρ t - (1 / (2 - ρ)) * lkern x t from
    funext (lpair_eq' x ρ hρ)]
  exact (integrable_lres hx hρ).sub ((integrable_lkern hx).const_mul _)

lemma integral_lpair {x : ℝ} (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re < 2) (hρ0 : ρ ≠ 0) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t, lpair x ρ t
      = (x : ℂ) ^ ρ / ρ ^ 2 - (Real.log x : ℂ) / ρ - 1 / ρ ^ 2 - (Real.log x : ℂ) / (2 - ρ) := by
  have hx0 : 0 < x := by linarith
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  rw [show lpair x ρ = fun t => lres x ρ t - (1 / (2 - ρ)) * lkern x t from
    funext (lpair_eq' x ρ hρ), integral_sub (integrable_lres hx0 hρ)
    ((integrable_lkern hx0).const_mul _), integral_const_mul, mul_sub, perron_lres x hx ρ hρ hρ0,
    integral_lkern hx]
  field_simp

theorem integral_norm_lpair_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 0 →
      ∫ t, ‖lpair x ρ t‖ ≤ C * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := integral_norm_pairTerm_le
  refine ⟨3 / 2 * C, by positivity, fun x hx ρ hρ hρ0 => ?_⟩
  have hρ2 : ρ.re < 2 := by linarith
  have hpt : ∀ t, ‖lpair x ρ t‖ ≤ 3 / 2 * ‖pairTerm x ρ t‖ := fun t => by
    rw [lpair_eq, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_add_one_div_le t) (norm_nonneg _)
  calc ∫ t, ‖lpair x ρ t‖ ≤ ∫ t, 3 / 2 * ‖pairTerm x ρ t‖ :=
        integral_mono (integrable_lpair hx hρ2).norm
          ((integrable_pairTerm hx hρ2).norm.const_mul _) hpt
    _ = 3 / 2 * ∫ t, ‖pairTerm x ρ t‖ := integral_const_mul _ _
    _ ≤ 3 / 2 * (C * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ)) := by gcongr; exact hC x hx ρ hρ hρ0
    _ = _ := by ring

variable {N : ℕ} [NeZero N]

/-- The log-weighted explicit formula. -/
theorem log_explicit_formula {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (x : ℕ) (hx : 1 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * (((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ) ^ 2)) ∧
    logSum χ x
      = -(∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
            (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
              * (((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ) ^ 2))
        - D χ 0 * (Real.log x : ℂ) + (lgammaPart χ x + gammaLogDeriv χ 2 * (Real.log x : ℂ)) := by
  set Λf := DirichletCharacter.completedLFunction χ with hΛf
  set L := DirichletCharacter.LFunction χ with hL
  set G := gammaLogDeriv χ with hG
  set Dz : ℂ → ℂ := fun z => deriv Λf z / Λf z with hD
  set m : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt Λf ρ : ℂ) with hm
  set c2 : ℂ := deriv L 2 / L 2 with hc2
  set lx : ℂ := (Real.log x : ℂ) with hlx
  have := countable_zeros hprim hχ
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hsre : ∀ t : ℝ, ((2 : ℂ) + t * I).re = 2 := fun t => by simp
  have hs_cont : Continuous fun t : ℝ => (2 : ℂ) + t * I := continuous_line
  have hΛd : Differentiable ℂ Λf := DirichletCharacter.differentiable_completedLFunction hχ
  have hLd : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → Λf z ≠ 0 := fun z hz =>
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  have hLne : ∀ z : ℂ, 1 ≤ z.re → L z ≠ 0 := fun z hz =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  obtain ⟨hsum_ε, b, hb⟩ := hadamard_logDeriv hΛd (completedLFunction_zero_ne_zero χ hχ hprim)
    (completedLFunction_growth χ hχ)
  have hzre : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    fun ρ => zero_re_mem hprim hχ ρ.2
  have hρ0 : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ) ≠ 0 :=
    fun ρ h => (hzre ρ).1.ne' (by simp [h])
  /- the zero family -/
  let F : {ρ : ℂ // Λf ρ = 0} → ℝ → ℂ := fun ρ t => m ρ * lpair x ρ t
  have hF_int : ∀ ρ, Integrable (F ρ) := fun ρ =>
    (integrable_lpair hx0 (by linarith [hzre ρ])).const_mul _
  obtain ⟨C, hC0, hC⟩ := integral_norm_lpair_le
  have hF_sum : Summable fun ρ => ∫ t, ‖F ρ t‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun ρ => ?_) ((hsum_ε (1 / 2) (by norm_num)).mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    simp only [F, m, norm_mul, Complex.norm_natCast, integral_const_mul]
    calc (analyticOrderNatAt Λf ρ : ℝ) * ∫ t, ‖lpair x ρ t‖
        ≤ (analyticOrderNatAt Λf ρ : ℝ) * (C * (x : ℝ) ^ (2 : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC x hx0 ρ (hzre ρ).2 (hρ0 ρ)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hF_hasSum : ∀ t : ℝ, HasSum (fun ρ => F ρ t) ((Dz ((2 : ℂ) + t * I) - Dz 2) * lkern x t) := by
    intro t
    obtain ⟨h1s, h1e⟩ := hb ((2 : ℂ) + t * I) (hΛne _ (by rw [hsre]; norm_num))
    obtain ⟨h2s, h2e⟩ := hb 2 (hΛne _ (by norm_num))
    have := (h1s.hasSum.sub h2s.hasSum).mul_right (lkern x t)
    convert this using 1
    · funext ρ
      simp only [F, m, lpair]
      ring
    · simp only [hD]
      rw [h1e, h2e]
      ring
  have hD_cont : Continuous fun t : ℝ => Dz ((2 : ℂ) + t * I) := by
    have hcd : Continuous (deriv Λf) := (hΛd.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hcd.comp hs_cont).div (hΛd.continuous.comp hs_cont)
      (fun t => hΛne _ (by simp))
  have hF1_int : Integrable fun t : ℝ => (Dz ((2 : ℂ) + t * I) - Dz 2) * lkern x t :=
    integrable_of_hasSum
      ((hD_cont.sub continuous_const).aestronglyMeasurable.mul (integrable_lkern hx0).1)
      hF_int hF_sum hF_hasSum
  set Rρ : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (x : ℂ) ^ (ρ : ℂ) / (ρ : ℂ) ^ 2
    - lx / ρ - 1 / (ρ : ℂ) ^ 2 - lx / (2 - ρ) with hRρ
  have hF1_integral : (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (Dz ((2 : ℂ) + t * I) - Dz 2) * lkern x t = ∑' ρ, m ρ * Rρ ρ := by
    rw [show (fun t : ℝ => (Dz ((2 : ℂ) + t * I) - Dz 2) * lkern x t)
        = fun t => ∑' ρ, F ρ t from funext fun t => (hF_hasSum t).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
    refine tsum_congr fun ρ => ?_
    simp only [F]
    rw [integral_const_mul, mul_left_comm,
      integral_lpair hx1 (by linarith [hzre ρ]) (hρ0 ρ)]
    simp only [hRρ, hlx, ofReal_natCast]
  /- Perron -/
  set a : ℕ → ℂ := fun n => (χ n : ℂ) * (Λ n : ℂ) with ha
  have ha_sum : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := by
    have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := 2)
      (by norm_num)).norm
    refine hs.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, a]
  have hP := perron_log_weighted a ha_sum x hx
  have hLS : ∀ z : ℂ, 1 < z.re → LSeries a z = -(Dz z - G z) := fun z hz => by
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz
    have h2 := logDeriv_LFunction_eq hχ hz
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hz,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz] at h1
    change LSeries a z = _ at h1
    rw [h1, neg_div, h2]
  have hc2' : c2 = Dz 2 - G 2 := logDeriv_LFunction_eq hχ (by norm_num)
  set H : ℝ → ℂ := fun t => LSeries a ((2 : ℂ) + t * I) * lkern x t with hH
  have hH_int : Integrable H := by
    have hcont : Continuous fun t : ℝ => LSeries a ((2 : ℂ) + t * I) := by
      have hcd : Continuous (deriv L) := (hLd.contDiff (n := 1)).continuous_deriv le_rfl
      have : (fun t : ℝ => LSeries a ((2 : ℂ) + t * I))
          = fun t : ℝ => -(deriv L ((2 : ℂ) + t * I) / L ((2 : ℂ) + t * I)) := by
        funext t
        have hz : 1 < ((2 : ℂ) + t * I).re := by rw [hsre]; norm_num
        rw [hLS _ hz, ← logDeriv_LFunction_eq hχ hz]
      rw [this]
      exact ((hcd.comp hs_cont).div (hLd.continuous.comp hs_cont)
        (fun t => hLne _ (by simp))).neg
    set B := ∑' n, ‖LSeries.term a 2 n‖
    have hbd : ∀ t : ℝ, ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ B := fun t => by
      have hs2 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := 2)
        (by norm_num)).norm
      have heq : (fun n => ‖LSeries.term a ((2 : ℂ) + t * I) n‖)
          = fun n => ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsre]; simp
      calc ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ ∑' n, ‖LSeries.term a ((2 : ℂ) + t * I) n‖ :=
            norm_tsum_le_tsum_norm (by rw [heq]; exact hs2)
        _ = B := by rw [heq]
    refine Integrable.mono' ((integrable_lkern hx0).norm.const_mul B)
      (hcont.aestronglyMeasurable.mul (integrable_lkern hx0).1)
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [hH]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _)
  have hF2 : (fun t : ℝ => (G ((2 : ℂ) + t * I) - G 2) * lkern x t)
      = fun t : ℝ => H t + (Dz ((2 : ℂ) + t * I) - Dz 2) * lkern x t + c2 * lkern x t := by
    funext t
    have hz : 1 < ((2 : ℂ) + t * I).re := by rw [hsre]; norm_num
    simp only [hH]
    rw [hLS _ hz, hc2']
    ring
  have hgamma : lgammaPart χ x = (1 / (2 * Real.pi) : ℂ) *
      ((∫ t, H t) + (∫ t : ℝ, (Dz ((2 : ℂ) + t * I) - Dz 2) * lkern x t)
        + c2 * ∫ t, lkern x t) := by
    unfold lgammaPart
    have e : (fun t : ℝ => (gammaLogDeriv χ (2 + t * I) - gammaLogDeriv χ 2) * lkern x t)
        = fun t : ℝ => (G ((2 : ℂ) + t * I) - G 2) * lkern x t := rfl
    rw [e, hF2, integral_add _ ((integrable_lkern hx0).const_mul _),
      integral_add hH_int hF1_int, integral_const_mul]
    exact hH_int.add hF1_int
  have hlog : logSum χ x = (1 / (2 * Real.pi) : ℂ) * ∫ t, H t := by
    unfold logSum
    rw [show ∑ n ∈ Finset.range (x + 1), (Λ n : ℂ) * χ n * (Real.log ((x : ℝ) / n) : ℂ)
        = ∑ n ∈ Finset.range (x + 1), a n * (Real.log ((x : ℝ) / n) : ℂ) from
      Finset.sum_congr rfl fun n _ => by simp only [a]; ring, hP]
  have hK : (1 / (2 * Real.pi) : ℂ) * ∫ t, lkern x t = lx := by
    rw [integral_lkern hx1, ← mul_assoc, one_div_mul_cancel hpi, one_mul]
  -- the identity before splitting the zero sum
  have hmain : logSum χ x = lgammaPart χ x - ∑' ρ, m ρ * Rρ ρ - c2 * lx := by
    rw [hlog, hgamma, ← hF1_integral, ← hK]
    ring
  /- splitting the zero sum -/
  have hsq : Summable fun ρ : {ρ : ℂ // Λf ρ = 0} =>
      (analyticOrderNatAt Λf ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
    have := hsum_ε 1 one_pos
    refine this.congr fun ρ => ?_
    norm_num
  have hS1 : Summable fun ρ : {ρ : ℂ // Λf ρ = 0} => m ρ * (((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ) ^ 2) := by
    refine Summable.of_norm_bounded (hsq.mul_left ((x : ℝ) + 1)) fun ρ => ?_
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    have h1 : ‖(x : ℂ) ^ (ρ : ℂ) - 1‖ ≤ (x : ℝ) + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      have : ‖(x : ℂ) ^ (ρ : ℂ)‖ = (x : ℝ) ^ (ρ : ℂ).re := by
        rw [show (x : ℂ) = ((x : ℝ) : ℂ) by simp, norm_cpow_eq_rpow_re_of_pos hx0]
      rw [this]
      have : (x : ℝ) ^ (ρ : ℂ).re ≤ (x : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (hzre ρ).2.le
      rw [Real.rpow_one] at this
      linarith
    have hρp : 0 < ‖(ρ : ℂ)‖ ^ 2 := by have := norm_pos_iff.2 (hρ0 ρ); positivity
    rw [mul_div_assoc', div_le_iff₀ hρp]
    calc (analyticOrderNatAt Λf ρ : ℝ) * ‖(x : ℂ) ^ (ρ : ℂ) - 1‖
        ≤ (analyticOrderNatAt Λf ρ : ℝ) * ((x : ℝ) + 1) := by gcongr
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hρp.ne']; ring
  obtain ⟨h2s, h2e⟩ := hb 2 (hΛne _ (by norm_num))
  obtain ⟨h0s, h0e⟩ := hb 0 (completedLFunction_zero_ne_zero χ hχ hprim)
  have h0e' : Dz 0 = b := by
    simp only [hD]
    rw [h0e]
    have : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (analyticOrderNatAt Λf ρ : ℂ) * (1 / (0 - ρ) + 1 / ρ) = 0 :=
      fun ρ => by
        rw [zero_sub, one_div_neg_eq_neg_one_div, neg_add_cancel, mul_zero]
    simp [this]
  have hsplit : ∑' ρ, m ρ * Rρ ρ = ∑' ρ : {ρ : ℂ // Λf ρ = 0},
        m ρ * (((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ) ^ 2)
      - lx * ∑' ρ : {ρ : ℂ // Λf ρ = 0}, m ρ * (1 / (2 - ρ) + 1 / ρ) := by
    rw [← tsum_mul_left, ← hS1.tsum_sub (h2s.mul_left lx)]
    refine tsum_congr fun ρ => ?_
    simp only [hRρ, m]
    have := hρ0 ρ
    have h2 : (2 : ℂ) - ρ ≠ 0 := two_sub_ne_zero' (by linarith [hzre ρ])
    field_simp
    ring
  have hD2 : ∑' ρ : {ρ : ℂ // Λf ρ = 0}, m ρ * (1 / (2 - ρ) + 1 / ρ) = Dz 2 - Dz 0 := by
    rw [h0e']; simp only [hD]; rw [h2e]; ring
  refine ⟨hS1, ?_⟩
  rw [hmain, hsplit, hD2, hc2']
  simp only [LLS.D, hD, hlx, hG, m]
  ring

end LLS.LogAux

end

section


/-!
# The gamma-factor term of the shifted Cesàro formula

On `Re s = 2`, `G(s+1) − G(3) = Σ_k (1/(2+m) − 1/(s+m))` with `m = 2k + 𝔞 + 1`, so integrating
against `x^s/(s(s+1))` gives `Σ_k tau x (2k + 𝔞 + 1)` (erdos-985's `tau`, the residue sum of the
digamma pole at `−m`). Together with `(1 − 1/x) G(3)` this is at most `Eshift x`.
-/

namespace LLS.ShiftAux

open Complex MeasureTheory Erdos985.Analytic Erdos985.Analytic.BoundsAux

variable {N : ℕ}

/-- The gamma part of the shifted Cesàro formula. -/
noncomputable def gammaPartS [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
    (gammaLogDeriv χ ((2 : ℂ) + t * I + 1) - gammaLogDeriv χ 3) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))

lemma hasSum_gammaLogDeriv_shift (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => 1 / (2 + ((2 * k + parity χ + 1 : ℕ) : ℂ))
        - 1 / (s + ((2 * k + parity χ + 1 : ℕ) : ℂ)))
      (gammaLogDeriv χ (s + 1) - gammaLogDeriv χ 3) := by
  have h1 := hasSum_gammaLogDeriv χ (s := s + 1) (by simp; linarith)
  have h3 := hasSum_gammaLogDeriv χ (s := 3) (by norm_num)
  convert h1.sub h3 using 1
  · funext k
    push_cast
    ring_nf
  · ring

lemma gamma_integrand_eq (χ : DirichletCharacter ℂ N) (x : ℕ) (t : ℝ) :
    (gammaLogDeriv χ ((2 : ℂ) + t * I + 1) - gammaLogDeriv χ 3) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      ∑' k : ℕ, gTerm x (2 * k + parity χ + 1) t := by
  have hs : 1 < ((2 : ℂ) + t * I).re := by simp
  have h := ((hasSum_gammaLogDeriv_shift χ hs).mul_right ((x : ℂ) ^ ((2 : ℂ) + t * I))).div_const
    (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
  rw [← h.tsum_eq]
  rfl

theorem gammaPartS_eq [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℕ) (hx : 1 ≤ x) :
    gammaPartS χ x = ∑' k : ℕ, (tau x (2 * k + parity χ + 1) : ℂ) := by
  obtain ⟨C, hC0, hC⟩ := perron_pair_integral_norm_le (δ := 1) (θ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hnorm : ∀ m : ℕ, ∫ t, ‖gTerm x m t‖ ≤
      C * (x : ℝ) ^ (2 : ℝ) * ((1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m)) := by
    intro m
    obtain ⟨hQi, hQb⟩ := hC x 2 hx0 two_pos (-(m : ℂ)) (by
      simp only [neg_re, natCast_re]; norm_num; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    simp only [ofReal_natCast, ofReal_ofNat, norm_neg, Complex.norm_natCast] at hQi hQb
    calc ∫ t : ℝ, ‖gTerm x m t‖ ≤ ∫ t : ℝ, 1 / (2 + (m : ℝ)) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ :=
          integral_mono (integrable_gTerm x hx m).norm (hQi.norm.const_mul _)
            (fun t => norm_gTerm_le x m t)
      _ = 1 / (2 + (m : ℝ)) * ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := integral_const_mul _ _
      _ ≤ 1 / (2 + (m : ℝ)) * (C * (x : ℝ) ^ (2 : ℝ) * (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hsumm : Summable (fun k : ℕ => ∫ t, ‖gTerm x (2 * k + parity χ + 1) t‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _))
      (fun k => (hnorm _).trans ?_) (summable_rpow32.mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    gcongr
    exact rpow_bound k _ (by omega)
  have hgp : gammaPartS χ x = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, ∑' k : ℕ, gTerm x (2 * k + parity χ + 1) t := by
    unfold gammaPartS
    congr 1
    congr 1
    funext t
    exact gamma_integrand_eq χ x t
  rw [hgp, ← integral_tsum_of_summable_integral_norm (fun k => integrable_gTerm x hx _) hsumm,
    ← tsum_mul_left]
  simp_rw [integral_gTerm x hx]

lemma re_gammaLogDeriv_three (χ : DirichletCharacter ℂ N) :
    (gammaLogDeriv χ 3).re = -(1 / 2) * Real.log Real.pi
      + (if parity χ = 0 then 1 - Real.log 2 - Real.eulerMascheroniConstant / 2
          else (1 - Real.eulerMascheroniConstant) / 2) := by
  unfold gammaLogDeriv
  have hp := parity_le_one χ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h
  · rw [h]
    have e : ((3 : ℂ) + ((0 : ℕ) : ℂ)) / 2 = 1 / 2 + 1 := by norm_num
    have hs : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    rw [e, digamma_apply_add_one _ hs, digamma_one_half]
    have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by norm_num)]; norm_num
    rw [hlog]
    simp only [↓reduceIte, add_re, mul_re, neg_re, ofReal_re, ofReal_im, sub_re, inv_re,
      div_re, one_re, one_im, re_ofNat, im_ofNat, normSq_apply]
    norm_num
    ring
  · rw [h]
    have e : ((3 : ℂ) + ((1 : ℕ) : ℂ)) / 2 = 1 + 1 := by norm_num
    have hs : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    rw [e, digamma_apply_add_one _ hs, digamma_one]
    simp only [one_ne_zero, ↓reduceIte, add_re, mul_re, neg_re, ofReal_re, ofReal_im,
      inv_one, one_re, re_ofNat, im_ofNat]
    norm_num
    ring


end LLS.ShiftAux

end

section


/-!
# The shifted Cesàro explicit formula (an exact identity, under GRH)

Perron's formula (`PerronKernel.perron_weighted`, line `Re s = 2`) for the coefficients
`a(n) = χ(n) Λ(n)/n`, whose `L`-series is `−L'/L(s + 1, χ)`. On the line,
`−L'/L(s+1) = −(D(s+1) − D(3)) + (G(s+1) − G(3)) − L'/L(3)`; Hadamard writes
`D(s+1) − D(3) = Σ_ρ m_ρ (1/(s − (ρ−1)) − 1/(2 − (ρ−1)))`, and each term integrates to
`−2π zeroTerm x (ρ − 1)` (`IdentityAux.integral_pairTerm` with the pole `w = ρ − 1`).

GRH is used only to make `Σ_ρ m_ρ/|ρ − 1|^{3/2}` summable (`|ρ − 1| = |ρ|` on the critical line).
-/

namespace LLS.ShiftAux

open Complex ArithmeticFunction MeasureTheory Erdos985 Erdos985.Analytic
open Erdos985.Analytic.IdentityAux
open scoped Classical

variable {N : ℕ} [NeZero N]

lemma norm_sub_one_eq {ρ : ℂ} (hρ : ρ.re = 1 / 2) : ‖ρ - 1‖ = ‖ρ‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero, hρ]
  norm_num

lemma term_shift (χ : DirichletCharacter ℂ N) (z : ℂ) (n : ℕ) :
    LSeries.term (fun n : ℕ => (χ n : ℂ) * (Λ n : ℂ) / n) z n
      = LSeries.term (fun n : ℕ => (χ n : ℂ) * (Λ n : ℂ)) (z + 1) n := by
  rw [LSeries.term_def, LSeries.term_def]
  split_ifs with hn
  · rfl
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [cpow_add _ _ hn', cpow_one]
    have : (n : ℂ) ^ z ≠ 0 := by rw [cpow_ne_zero_iff]; left; exact hn'
    field_simp

lemma LSeries_shift (χ : DirichletCharacter ℂ N) (z : ℂ) :
    LSeries (fun n : ℕ => (χ n : ℂ) * (Λ n : ℂ) / n) z
      = LSeries (fun n : ℕ => (χ n : ℂ) * (Λ n : ℂ)) (z + 1) := by
  unfold LSeries
  exact tsum_congr fun n => term_shift χ z n

/-- The shifted Cesàro explicit formula (exact identity). -/
theorem shift_identity (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℕ) (hx : 1 ≤ x) :
    cesShift χ x
      = (∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
            (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
              * zeroTerm x ((ρ : ℂ) - 1))
        + gammaPartS χ x
        - (1 - 1 / (x : ℂ)) * (deriv (DirichletCharacter.LFunction χ) 3
            / DirichletCharacter.LFunction χ 3) := by
  set Λf := DirichletCharacter.completedLFunction χ with hΛf
  set L := DirichletCharacter.LFunction χ with hL
  set G := gammaLogDeriv χ with hG
  set D : ℂ → ℂ := fun z => deriv Λf z / Λf z with hD
  set m : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt Λf ρ : ℂ) with hm
  set c3 : ℂ := deriv L 3 / L 3 with hc3
  have := countable_zeros hprim hχ
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hsre : ∀ t : ℝ, ((2 : ℂ) + t * I).re = 2 := fun t => by simp
  have hs_cont : Continuous fun t : ℝ => (2 : ℂ) + t * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hs1_cont : Continuous fun t : ℝ => (2 : ℂ) + t * I + 1 := hs_cont.add continuous_const
  have hΛd : Differentiable ℂ Λf := DirichletCharacter.differentiable_completedLFunction hχ
  have hLd : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → Λf z ≠ 0 := fun z hz =>
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  have hLne : ∀ z : ℂ, 1 ≤ z.re → L z ≠ 0 := fun z hz =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  obtain ⟨hsum_ε, b, hb⟩ := hadamard_logDeriv hΛd (completedLFunction_zero_ne_zero χ hχ hprim)
    (completedLFunction_growth χ hχ)
  have hzre : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    fun ρ => zero_re_mem hprim hχ ρ.2
  have hcrit : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ).re = 1 / 2 :=
    fun ρ => completedLFunction_zero_re hGRH hprim hχ ρ.2
  have hw2 : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, ((ρ : ℂ) - 1).re < 2 := fun ρ => by
    simp only [sub_re, one_re]; linarith [hzre ρ]
  have hw1 : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, ((ρ : ℂ) - 1).re < 1 := fun ρ => by
    simp only [sub_re, one_re]; linarith [hzre ρ]
  have hw0 : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ) - 1 ≠ 0 := fun ρ h => by
    have := congrArg Complex.re h; simp at this; linarith [hzre ρ]
  have hwm1 : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ) - 1 ≠ -1 := fun ρ h => by
    have := congrArg Complex.re h; simp at this; linarith [hzre ρ]
  /- The family of zero terms. -/
  let F : {ρ : ℂ // Λf ρ = 0} → ℝ → ℂ := fun ρ t => m ρ * pairTerm x ((ρ : ℂ) - 1) t
  have hF_int : ∀ ρ, Integrable (F ρ) := fun ρ =>
    (integrable_pairTerm hx0 (hw2 ρ)).const_mul _
  obtain ⟨C, hC0, hC⟩ := integral_norm_pairTerm_le
  have hF_sum : Summable fun ρ => ∫ t, ‖F ρ t‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun ρ => ?_) ((hsum_ε (1 / 2) (by norm_num)).mul_left (C * (x : ℝ) ^ (2 : ℝ)))
    simp only [F, m, norm_mul, Complex.norm_natCast, integral_const_mul]
    have h := hC x hx0 ((ρ : ℂ) - 1) (hw1 ρ) (hw0 ρ)
    rw [norm_sub_one_eq (hcrit ρ)] at h
    calc (analyticOrderNatAt Λf ρ : ℝ) * ∫ t, ‖pairTerm x ((ρ : ℂ) - 1) t‖
        ≤ (analyticOrderNatAt Λf ρ : ℝ) * (C * (x : ℝ) ^ (2 : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  have hF_hasSum : ∀ t : ℝ,
      HasSum (fun ρ => F ρ t) ((D ((2 : ℂ) + t * I + 1) - D 3) * kern x t) := by
    intro t
    obtain ⟨h1s, h1e⟩ := hb ((2 : ℂ) + t * I + 1) (hΛne _ (by norm_num))
    obtain ⟨h2s, h2e⟩ := hb 3 (hΛne _ (by norm_num))
    have := (h1s.hasSum.sub h2s.hasSum).mul_right (kern x t)
    convert this using 1
    · funext ρ
      simp only [F, m, pairTerm]
      have e1 : (2 : ℂ) + t * I - ((ρ : ℂ) - 1) = (2 : ℂ) + t * I + 1 - ρ := by ring
      have e2 : (2 : ℂ) - ((ρ : ℂ) - 1) = 3 - ρ := by ring
      rw [e1, e2]
      ring
    · simp only [hD]
      rw [h1e, h2e]
      ring
  have hD_cont : Continuous fun t : ℝ => D ((2 : ℂ) + t * I + 1) := by
    have hcd : Continuous (deriv Λf) := (hΛd.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hcd.comp hs1_cont).div (hΛd.continuous.comp hs1_cont)
      (fun t => hΛne _ (by norm_num))
  have hF1_int : Integrable fun t : ℝ => (D ((2 : ℂ) + t * I + 1) - D 3) * kern x t :=
    integrable_of_hasSum
      ((hD_cont.sub continuous_const).aestronglyMeasurable.mul (integrable_kern hx0).1)
      hF_int hF_sum hF_hasSum
  have hF1_integral : ∫ t : ℝ, (D ((2 : ℂ) + t * I + 1) - D 3) * kern x t
      = ∑' ρ : {ρ : ℂ // Λf ρ = 0}, m ρ * (-(2 * Real.pi) * zeroTerm x ((ρ : ℂ) - 1)) := by
    rw [show (fun t : ℝ => (D ((2 : ℂ) + t * I + 1) - D 3) * kern x t)
        = fun t => ∑' ρ, F ρ t from funext fun t => (hF_hasSum t).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun ρ => ?_
    simp only [F]
    rw [integral_const_mul, integral_pairTerm x hx (hw2 ρ) (hw0 ρ) (hwm1 ρ)]
  /- Perron. -/
  set a : ℕ → ℂ := fun n => (χ n : ℂ) * (Λ n : ℂ) / n with ha
  have ha_sum : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := by
    have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := 3)
      (by norm_num)).norm
    refine hs.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      simp only [hn, ↓reduceIte, a, norm_div, Complex.norm_natCast, re_ofNat]
      rw [show ((n : ℝ)) ^ (3 : ℝ) = (n : ℝ) ^ (2 : ℝ) * n by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add hn0, Real.rpow_one]]
      field_simp
      rfl
  have hP := PerronKernel.perron_weighted a 2 two_pos ha_sum x hx
  simp only [ofReal_ofNat] at hP
  have hLS : ∀ z : ℂ, 1 < z.re → LSeries a z = -(D (z + 1) - G (z + 1)) := fun z hz => by
    have hz1 : 1 < (z + 1).re := by simp only [add_re, one_re]; linarith
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz1
    have h2 := logDeriv_LFunction_eq hχ hz1
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hz1,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz1] at h1
    rw [LSeries_shift]
    change LSeries (fun n => (χ n : ℂ) * (Λ n : ℂ)) (z + 1) = _
    simp only [Pi.mul_def] at h1
    rw [h1, neg_div, h2]
  have hc3' : c3 = D 3 - G 3 := logDeriv_LFunction_eq hχ (by norm_num)
  set H : ℝ → ℂ := fun t => LSeries a ((2 : ℂ) + t * I) * (x : ℂ) ^ ((2 : ℂ) + t * I)
    / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) with hH
  have hH_eq : ∀ t : ℝ, H t = LSeries a ((2 : ℂ) + t * I) * kern x t := fun t => by
    simp only [hH, kern, ofReal_natCast]
    ring
  have hH_int : Integrable H := by
    have hcont : Continuous fun t : ℝ => LSeries a ((2 : ℂ) + t * I) := by
      have hcd : Continuous (deriv L) := (hLd.contDiff (n := 1)).continuous_deriv le_rfl
      have : (fun t : ℝ => LSeries a ((2 : ℂ) + t * I))
          = fun t : ℝ => -(deriv L ((2 : ℂ) + t * I + 1) / L ((2 : ℂ) + t * I + 1)) := by
        funext t
        have hz : 1 < ((2 : ℂ) + t * I).re := by rw [hsre]; norm_num
        have hz1 : 1 < ((2 : ℂ) + t * I + 1).re := by simp
        rw [hLS _ hz, ← logDeriv_LFunction_eq hχ hz1]
      rw [this]
      exact ((hcd.comp hs1_cont).div (hLd.continuous.comp hs1_cont)
        (fun t => hLne _ (by norm_num))).neg
    set B := ∑' n, ‖LSeries.term a 2 n‖
    have hs2 : Summable fun n => ‖LSeries.term a 2 n‖ := by
      refine ha_sum.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [a]
      · simp [hn]
    have hbd : ∀ t : ℝ, ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ B := fun t => by
      have heq : (fun n => ‖LSeries.term a ((2 : ℂ) + t * I) n‖)
          = fun n => ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsre]; simp
      calc ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ ∑' n, ‖LSeries.term a ((2 : ℂ) + t * I) n‖ :=
            norm_tsum_le_tsum_norm (by rw [heq]; exact hs2)
        _ = B := by rw [heq]
    have : H = fun t : ℝ => LSeries a ((2 : ℂ) + t * I) * kern x t := funext hH_eq
    rw [this]
    refine Integrable.mono' ((integrable_kern hx0).norm.const_mul B)
      (hcont.aestronglyMeasurable.mul (integrable_kern hx0).1)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _)
  /- Decomposition of the gamma part. -/
  have hF2 : (fun t : ℝ => (G ((2 : ℂ) + t * I + 1) - G 3) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))
      = fun t : ℝ => H t + (D ((2 : ℂ) + t * I + 1) - D 3) * kern x t + c3 * kern x t := by
    funext t
    have hz : 1 < ((2 : ℂ) + t * I).re := by rw [hsre]; norm_num
    rw [hH_eq, hLS _ hz, hc3']
    simp only [kern, ofReal_natCast]
    ring
  have hgamma : gammaPartS χ x = (1 / (2 * Real.pi) : ℂ) *
      ((∫ t, H t) + (∫ t : ℝ, (D ((2 : ℂ) + t * I + 1) - D 3) * kern x t)
        + c3 * ∫ t, kern x t) := by
    unfold gammaPartS
    rw [← hG, hF2, integral_add _ ((integrable_kern hx0).const_mul _),
      integral_add hH_int hF1_int, integral_const_mul]
    exact hH_int.add hF1_int
  /- Assemble. -/
  have hces : cesShift χ x = ∑ n ∈ Finset.Ioo 0 x, a n * (1 - (n : ℂ) / x) := by
    unfold cesShift
    rw [show ∑ n ∈ Finset.range x, (Λ n : ℂ) * χ n / n * (1 - (n : ℂ) / x)
        = ∑ n ∈ Finset.range x, a n * (1 - (n : ℂ) / x) from
      Finset.sum_congr rfl fun n _ => by simp only [a]; ring]
    symm
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · rw [Finset.mem_Ioo] at hn; rw [Finset.mem_range]; omega
    · have : n = 0 := by rw [Finset.mem_Ioo] at hn'; rw [Finset.mem_range] at hn; omega
      subst this
      simp [a]
  have hces' : cesShift χ x = (1 / (2 * Real.pi) : ℂ) * ∫ t, H t := by
    rw [hces, hP]
  have hK := integral_kern hx1
  have htsum : ∑' ρ : {ρ : ℂ // Λf ρ = 0}, m ρ * (-(2 * Real.pi) * zeroTerm x ((ρ : ℂ) - 1))
      = -(2 * Real.pi) * ∑' ρ : {ρ : ℂ // Λf ρ = 0}, m ρ * zeroTerm x ((ρ : ℂ) - 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  rw [hgamma, hces', hF1_integral, htsum, hK]
  simp only [ofReal_natCast]
  field_simp
  ring

end LLS.ShiftAux

end

section


/-!
# The zero part of the shifted Cesàro formula, under GRH

`Σ_ρ m_ρ zeroTerm x (ρ − 1) = (D(3) − D(1)) − (D(3) − D(0))/x − Z` with
`Z = Σ_ρ m_ρ x^{ρ−1}/((ρ−1)ρ)` and `|Z| ≤ Σ_ρ m_ρ/|ρ|² / √x`, by Hadamard at `3`, `1`, `0`.
-/

namespace LLS.ShiftAux

open Complex Erdos985 Erdos985.Analytic Erdos985.Analytic.IdentityAux

variable {N : ℕ} [NeZero N]

/-- Under GRH, `Σ_ρ m_ρ/|ρ|²` converges. -/
theorem summable_Z2 (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  obtain ⟨hsum_ε, -⟩ := hadamard_logDeriv (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ρ => ?_)
    ((hsum_ε (1 / 2) (by norm_num)).mul_left 2)
  have hre := completedLFunction_zero_re hGRH hprim hχ ρ.2
  have hn : (1 / 2 : ℝ) ≤ ‖(ρ : ℂ)‖ := by
    have := Complex.abs_re_le_norm (ρ : ℂ); rw [hre] at this; norm_num at this ⊢; linarith
  have hn0 : 0 < ‖(ρ : ℂ)‖ := by linarith
  have hsq : (1 / 2 : ℝ) ≤ ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
    calc (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have e : ‖(ρ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) * ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hn0, show (1 + 1 / 2 + 1 / 2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hp : 0 < ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) := by positivity
  have hm : (0 : ℝ) ≤ analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ :=
    Nat.cast_nonneg _
  rw [e, div_le_iff₀ (by positivity)]
  calc (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
      = 2 * ((analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
          / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) * (‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) * (1 / 2)) := by
        field_simp
    _ ≤ 2 * ((analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ)
          / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) * (‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)
            * ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ)) := by gcongr

theorem zeroPart_eq (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℕ) (hx : 1 ≤ x) :
    ∃ Z : ℂ, ‖Z‖ ≤ Z2 χ / √(x : ℝ) ∧
      ∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
          (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
            * zeroTerm x ((ρ : ℂ) - 1)
        = (D χ 3 - D χ 1) - (D χ 3 - D χ 0) / x - Z := by
  set Λf := DirichletCharacter.completedLFunction χ with hΛf
  set m : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt Λf ρ : ℂ) with hm
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  obtain ⟨-, b, hb⟩ := hadamard_logDeriv (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → Λf z ≠ 0 := fun z hz =>
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  have hH : ∀ z : ℂ, Λf z ≠ 0 →
      HasSum (fun ρ : {ρ : ℂ // Λf ρ = 0} => m ρ * (1 / (z - ρ) + 1 / ρ)) (D χ z - b) := by
    intro z hz
    obtain ⟨hs, he⟩ := hb z hz
    have : D χ z - b = ∑' ρ : {ρ : ℂ // Λf ρ = 0}, m ρ * (1 / (z - ρ) + 1 / ρ) := by
      unfold D; rw [he]; ring
    rw [this]; exact hs.hasSum
  have h3 := hH 3 (hΛne _ (by norm_num))
  have h1 := hH 1 (hΛne _ (by norm_num))
  have h0 := hH 0 (completedLFunction_zero_ne_zero χ hχ hprim)
  have hb0 : D χ 0 - b = 0 := by
    rw [← h0.tsum_eq]
    simp
  have hzre : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    fun ρ => zero_re_mem hprim hχ ρ.2
  have hcrit : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ).re = 1 / 2 :=
    fun ρ => completedLFunction_zero_re hGRH hprim hχ ρ.2
  set Zt : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ =>
    m ρ * ((x : ℂ) ^ ((ρ : ℂ) - 1) / (((ρ : ℂ) - 1) * ρ)) with hZt
  have hZn : ∀ ρ, ‖Zt ρ‖ = (analyticOrderNatAt Λf ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 / √(x : ℝ) := by
    intro ρ
    simp only [Zt, m, norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (show 0 < x by omega), sub_re, one_re, hcrit ρ,
      norm_sub_one_eq (hcrit ρ)]
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx0.le,
      ← Real.sqrt_eq_rpow]
    field_simp
  have hZs : Summable Zt := by
    refine Summable.of_norm ?_
    simp_rw [hZn]
    exact (summable_Z2 hGRH hprim hχ).div_const _
  refine ⟨∑' ρ, Zt ρ, ?_, ?_⟩
  · calc ‖∑' ρ, Zt ρ‖ ≤ ∑' ρ, ‖Zt ρ‖ := norm_tsum_le_tsum_norm hZs.norm
      _ = Z2 χ / √(x : ℝ) := by
        simp_rw [hZn]
        rw [tsum_div_const]
        rfl
  · have hterm : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, m ρ * zeroTerm x ((ρ : ℂ) - 1)
        = m ρ * (1 / (3 - ρ) + 1 / ρ) - m ρ * (1 / (1 - ρ) + 1 / ρ)
          - 1 / (x : ℂ) * (m ρ * (1 / (3 - ρ) + 1 / ρ)) - Zt ρ := by
      intro ρ
      have hr0 : (ρ : ℂ) ≠ 0 := fun h => by have := hzre ρ; rw [h] at this; simp at this
      have hr1 : (ρ : ℂ) - 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith [hzre ρ]
      have hr1' : (1 : ℂ) - ρ ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith [hzre ρ]
      have hr3 : (3 : ℂ) - ρ ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith [hzre ρ]
      have hr2 : (2 : ℂ) - ((ρ : ℂ) - 1) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith [hzre ρ]
      have hr4 : (ρ : ℂ) - 1 + 1 ≠ 0 := by simpa using hr0
      have hr5 : (1 : ℂ) + ((ρ : ℂ) - 1) ≠ 0 := by simpa using hr0
      simp only [Zt, zeroTerm]
      rw [cpow_neg_one]
      field_simp
      ring
    have hS := ((h3.sub h1).sub (h3.mul_left (1 / (x : ℂ)))).sub hZs.hasSum
    rw [show (fun ρ : {ρ : ℂ // Λf ρ = 0} => m ρ * zeroTerm x ((ρ : ℂ) - 1)) = _ from
      funext hterm, hS.tsum_eq]
    have : b = D χ 0 := by linear_combination -hb0
    rw [this]
    field_simp
    ring

end LLS.ShiftAux

end

section



/-!
# The derivative of `L'/L` at a real point `σ > 1`

Termwise differentiation of the Hadamard series of `D = Λ'/Λ` and of the digamma series of
`G = gammaLogDeriv χ` on a small ball around `σ`:
`(L'/L)'(σ) = D'(σ) − G'(σ) = −Σ_ρ m_ρ/(σ−ρ)² − Σ_k 1/(σ+m_k)²`, `m_k = 2k + 𝔞`.
-/

namespace LLS.ShiftLogAux

open Complex ArithmeticFunction Erdos985 Erdos985.Analytic Erdos985.Analytic.BoundsAux


variable {N : ℕ} [NeZero N]





end LLS.ShiftLogAux

end

section


/-!
# The log-weighted explicit formula with a real shift `σ > 1` (an exact identity)

With `a(n) = χ(n)Λ(n)n^{−σ}` (so `L_a(s) = −L'/L(s + σ)`), Perron on `Re s = 2` and the
decomposition `−L'/L(z) = −(D(z) − D(u)) + (G(z) − G(u)) − L'/L(u)`, `u = 2 + σ`, give
`Σ_{n≤x} a(n) log(x/n) = −Σ_ρ m_ρ R(ρ − σ) − Σ_k R(−(σ + m_k)) − L'/L(u) log x`
with `R(w) = x^w/w² − log x/w − 1/w² − log x/(2 − w)` (`LLS.LogAux.integral_lpair`).
-/

namespace LLS.ShiftLogAux

open Complex ArithmeticFunction MeasureTheory Erdos985 Erdos985.Analytic
  Erdos985.Analytic.PerronAux Erdos985.Analytic.IdentityAux Erdos985.Analytic.BoundsAux LLS.LogAux
open scoped Classical


variable {N : ℕ} [NeZero N]


end LLS.ShiftLogAux

end

section



/-! # The log-weighted explicit formula with a real shift `σ > 1` (LLS proof of Lemma 2.5) -/

namespace LLS

open Complex ArithmeticFunction Erdos985 Erdos985.Analytic Erdos985.Analytic.BoundsAux
  LLS.ShiftLogAux

variable {N : ℕ} [NeZero N]


end LLS

end

section


/-!
# LLS Lemma 2.5: `log |L(1, χ)|` from the shifted formula, integrated over `σ ∈ (1, ∞)`

For real `σ ≥ 1` put
`H(σ) = Re A(σ) + log x · log |L(σ)| + Re (L'/L)(σ)`, with
`A(σ) = −Σ_{n≤x} Λ(n)χ(n) log(x/n) n^{−σ}/log n`. Then `H'(σ)` is the real part of the
expression bounded in `LLS.shifted_log_bound`, so `|H'(σ)| ≤ e(σ) = x^{1/2−σ} Z2 + 2x^{−σ}`
for `σ > 1`. With `P(σ) = −(x^{1/2−σ} Z2 + 2x^{−σ})/log x` (so `P' = e`), both `H + P` and
`P − H` are monotone on `[1, ∞)`. Since `H(T), P(T) → 0` as `T → ∞`, `|H(1)| ≤ −P(1)`, which is
the lemma after dividing by `log x`. No integral over `σ` is needed.
-/

namespace LLS

open Complex ArithmeticFunction Erdos985 Filter Topology Set

namespace L1Int

variable {N : ℕ} [NeZero N]
















/-! ### The comparison function `P` -/





/-! ### `H(T) → 0` -/






/-! ### `H(1)` -/


end L1Int

open L1Int

variable {N : ℕ} [NeZero N]


end LLS

end

section



/-! # LLS Lemma 2.3: the shifted Cesàro explicit formula, under GRH

Assembly of `LLS.ShiftAux.shift_identity` (Perron + Hadamard, exact),
`LLS.ShiftAux.zeroPart_eq` (the zero sum, `|Z| ≤ Z2/√x`), the functional equation
`D(0, χ) = −(log N + D(1, χ⁻¹))` and `LLS.ShiftAux.re_gamma_shift_le` (gamma part).
-/

namespace LLS

open Complex Erdos985 Erdos985.Analytic ShiftAux

variable {N : ℕ} [NeZero N]


end LLS

end

section



/-! # LLS Lemma 2.3, the other direction, and `D(1) = G(1) + L'/L(1)`

The lower bound reuses the exact identity behind `LLS.re_cesShift_le`
(`ShiftAux.shift_identity`, `ShiftAux.zeroPart_eq`). For the gamma part, each residue term
`tau x m` (`m ≥ 2`) is at least `1/(m+2) − 1/m`, and these telescope to `−1/3` (even
characters, `m = 3, 5, …`) or `−1/2` (odd characters, `m = 2, 4, …`).
-/

namespace LLS

open Complex ArithmeticFunction Erdos985 Erdos985.Analytic Erdos985.Analytic.BoundsAux ShiftAux

variable {N : ℕ} [NeZero N]

lemma tau_ge_tele (x : ℝ) (hx : 1 ≤ x) (m : ℕ) (hm : 2 ≤ m) :
    1 / ((m : ℝ) + 2) - 1 / m ≤ tau x m := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  set y := 1 / x with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by linarith)]; exact hx
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : y ^ m ≤ y := pow_le_of_le_one hy0.le hy1 hm0
  have hpow0 : 0 ≤ y ^ m := by positivity
  have h1 : (m : ℝ) - 1 ≠ 0 := by intro h; linarith
  have h2 : (m : ℝ) ≠ 0 := by intro h; linarith
  have h3 : (2 : ℝ) + m ≠ 0 := by intro h; linarith
  have e : (1 - y) / (2 + (m : ℝ)) - (y ^ m / ((m : ℝ) * ((m : ℝ) - 1)) + 1 / m - y / ((m : ℝ) - 1))
      - (1 / ((m : ℝ) + 2) - 1 / m)
      = (y * (2 * (m : ℝ) - 2) + (y - y ^ m) * ((m : ℝ) + 2))
        / ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  apply div_nonneg
  · have : 0 ≤ (y - y ^ m) * ((m : ℝ) + 2) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ y * (2 * (m : ℝ) - 2) := mul_nonneg hy0.le (by linarith)
    linarith
  · have : 0 ≤ (m : ℝ) - 1 := by linarith
    positivity

/-- Telescoping: `Σ_k (1/(2k + a) − 1/(2k + a + 2)) = 1/a` for `a > 0`. -/
lemma hasSum_tele (a : ℝ) (ha : 0 < a) :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + a) - 1 / (2 * (k : ℝ) + a + 2)) (1 / a) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / (2 * (k : ℝ) + a) - 1 / (2 * (k : ℝ) + a + 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hps : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / (2 * (i : ℝ) + a) - 1 / (2 * (i : ℝ) + a + 2))
      = 1 / a - 1 / (2 * (n : ℝ) + a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf
  simp_rw [hps]
  have h : Filter.Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ) + a)) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) + a) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have := h2.inv_tendsto_atTop
    simp only [one_div]
    exact this
  simpa using h.const_sub (1 / a)



/-- `Λ'/Λ(1) = G(1) + L'/L(1)` at the edge of the half-plane of convergence. -/
theorem D_one_eq {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    D χ 1 = gammaLogDeriv χ 1
      + deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1 := by
  have hs0 : 0 < (1 : ℂ).re := by norm_num
  have hL : DirichletCharacter.LFunction χ 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)
  have hγ := StepAAux.gammaFactor_ne_zero χ hs0
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[nhds 1]
      fun w => DirichletCharacter.gammaFactor χ w * DirichletCharacter.LFunction χ w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℂ) ∈ {w : ℂ | 0 < w.re} from hs0)] with w hw
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w
      (Or.inl fun h => by rw [h] at hw; simp at hw),
      mul_div_cancel₀ _ (StepAAux.gammaFactor_ne_zero χ hw)]
  have hd : HasDerivAt (fun w => DirichletCharacter.gammaFactor χ w
      * DirichletCharacter.LFunction χ w) _ 1 :=
    (StepAAux.hasDerivAt_gammaFactor χ hs0).mul
      (DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hχ)).hasDerivAt
  unfold D
  rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds]
  field_simp

end LLS

end

section


/-! # An unconditional Mertens-type lower bound

`Σ_{n<x} Λ(n)/n · (1 − n/x) = (1/x) Σ_{k<x} A(k)` with `A(k) = Σ_{n≤k} Λ(n)/n`, and
`k A(k) ≥ log k!` (Chebyshev's identity `log k! = Σ_{d≤k} Λ(d) ⌊k/d⌋`), together with Stirling's
lower bound `log k! ≥ k log k − k + ½ log k + ½ log 2π` (Mathlib).
-/

namespace LLS

open ArithmeticFunction Finset








end LLS

end

section


/-!
# An unconditional upper bound `Σ_{n<N} Λ(n)/n (1 − n/N) ≤ log N − 1 + 1/N`

`N Σ_{n<N} Λ(n)/n (1 − n/N) = Σ_{d≤N−1} Λ(d)(N − d)/d ≤ Σ_{d≤N−1} Λ(d) ⌊(N−1)/d⌋ = log (N−1)!`
(Chebyshev's identity) and `log (N−1)! ≤ N log N − N + 1` (comparison with `∫_1^N log t`).
-/

namespace LLS

open ArithmeticFunction Finset




end LLS

end

section


/-!
# Shared definitions for the proof of Robin's theorem

* `psi1 t = Σ_{n ≤ t} Λ(n) (t − n) = ∫₀ᵗ ψ`, the integrated Chebyshev function;
* `cp p = −log(1 − 1/p)`, the local factor of Mertens' product;
* `primeSum f x = Σ_{p ≤ x, p prime} f p`;
* `epsR x = log(1 + 1/x) / log x`, the exponent used to bound `σ(n)/n` when `log n = x`;
* `gainSum x = Σ_{p ≤ x} min(1/p², ε log p)`;
* `wM t = (1 + log t)/(t² log² t) = −(d/dt) 1/(t log t)`, the Mertens weight.
-/

namespace Robin

open ArithmeticFunction Real

/-- `Ψ₁(t) = Σ_{n ≤ t} Λ(n)(t − n)`. -/
noncomputable def psi1 (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (Λ n : ℝ) * (t - n)






end Robin

end

section


/-!
# An Abelian lemma for Mellin-type averages

If `F t → C` as `t → ∞` and `F(t) t^{-s}` is integrable on `(1, ∞)` for every `s > 1`, then
`(s − 1) ∫₁^∞ F(t) t^{-s} dt → C` as `s → 1⁺`.
-/

namespace Robin

open Filter Topology Real MeasureTheory Set

/-- `∫₁^∞ t^{-s} dt = 1/(s-1)` for `s > 1`. -/
lemma integral_Ioi_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    ∫ t in Ioi (1:ℝ), t ^ (-s) = 1 / (s - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, one_rpow]
  have h1 : -s + 1 = -(s - 1) := by ring
  rw [h1, div_neg, neg_div, neg_neg]




end Robin

end

section


/-!
# The Mellin transform of the Mertens sum

For `s > 1`, `(s − 1) ∫₁^∞ P(t) t^{-s} dt = Σ_p c_p p^{1-s}`, where `P = primeSum cp`.
We index the prime sum by `ℕ`, using `aP n = c_n` for prime `n` and `0` otherwise.
-/

namespace Robin

open Filter Topology Real MeasureTheory Set

















end Robin

end

section


/-!
# Comparison of the Mertens series with `log ζ(s)`

* `log_riemannZeta_re_eq_tsum`: for real `s > 1`, `log ζ(s) = Σ_p −log(1 − p^{−s})`;
* `tendsto_tsum_aP_sub_bZ`: `Σ_p (c_p p^{1−s} − (−log(1 − p^{−s}))) → 0` as `s → 1⁺`;
* `tendsto_log_zeta_add_log`: `log ζ(s) + log(s − 1) → 0` as `s → 1⁺`.
-/

namespace Robin

open Filter Topology Real MeasureTheory Set







end Robin

end

section




/-!
# Mertens' constant is `γ`

If `Σ_{p ≤ x} −log(1 − 1/p) − log log x` converges, its limit is `γ`. Proof: for `s > 1`,
`(s−1)∫₁^∞ P(t) t^{−s} dt = Σ_p c_p p^{1−s} = log ζ(s) + o(1)`, `log((s−1)ζ(s)) → 0`, and
Mathlib's `eulerMascheroniConstant_eq_neg_integral_log_log` gives
`(s−1)∫₁^∞ log log t · t^{−s} dt = −γ − log(s−1)`; an Abelian argument finishes.
-/

namespace Robin

open Filter Topology Real MeasureTheory Set


end Robin

end

section


/-!
# Analytic ingredients for `mertens_RH`

Abel summation for `Σ 1/p` against `θ`, the resulting constancy of
`D₁(x) = Σ_{p≤x} 1/p − log log x − (θ x − x)/(x log x) + ∫_x^∞ (θ t − t) w(t) dt`,
bounds on the error terms under `|θ t − t| ≤ C t^{3/4}`, and the convergent sum
`K = Σ_p (c_p − 1/p)`.
-/

namespace Robin

open Filter Topology Real Chebyshev MeasureTheory Set





section Err

variable {C : ℝ} (hC : ∀ t : ℝ, 2 ≤ t → |θ t - t| ≤ C * t ^ ((3 : ℝ) / 4))
include hC







end Err







/-! ### The convergent sum `K = Σ_p (c_p − 1/p)` -/










end Robin

end

section



/-!
# Mertens' third theorem with an explicit remainder

If `θ(t) − t = O(t^{3/4})`, then for `x ≥ 2`
`Σ_{p≤x} c_p = γ + log log x + (θ(x) − x)/(x log x) − ∫_x^∞ (θ(t) − t) w(t) dt − Σ_{p>x}(c_p − 1/p)`
(Abel summation for `Σ 1/p`; the constant is identified by `mertens_const_eq_gamma`).
We keep the inequality obtained by dropping the last (nonnegative) sum.
-/

namespace Robin

open Filter Topology Real Chebyshev MeasureTheory Set


end Robin

end

section


/-!
# The integrated Chebyshev function `Ψ₁` and pointwise bounds for `ψ`

From `|Ψ₁(m) − m²/2| ≤ m^{3/2}/20 + 3m` at natural `m` (which is `BachBound` multiplied by `m`)
we get the bound for real `t`, and pointwise bounds for `ψ` by monotone differencing:
`(Ψ₁(s) − Ψ₁(s−h))/h ≤ ψ(s) ≤ (Ψ₁(s+h) − Ψ₁(s))/h`.
-/

namespace Robin

open ArithmeticFunction Real Chebyshev

/-- The hypothesis in the form "Ψ₁ at integers". (`BachBound` multiplied by `m`.) -/
def Psi1NatBound : Prop :=
  ∀ m : ℕ, 1 ≤ m → |psi1 m - (m : ℝ) ^ 2 / 2| ≤ (m : ℝ) ^ ((3 : ℝ) / 2) / 20 + 3 * m

/-- Extending a sum over `n ≤ ⌊s⌋₊` to `n ≤ N`, when the new terms vanish. -/
lemma sum_range_floor_eq (s : ℝ) {N : ℕ} (hN : ⌊s⌋₊ ≤ N) (f g : ℕ → ℝ)
    (h0 : f 0 = g 0) (h1 : ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ s → f n = g n)
    (h2 : ∀ n : ℕ, s < n → g n = 0) :
    ∑ n ∈ Finset.range (⌊s⌋₊ + 1), f n = ∑ n ∈ Finset.range (N + 1), g n := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega) :
    Finset.range (⌊s⌋₊ + 1) ⊆ Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · exact h0
    · simp only [Finset.mem_range] at hn
      exact h1 n hn0 ((Nat.le_floor_iff' hn0).mp (by omega))
  · intro n _ hn
    simp only [Finset.mem_range, not_lt] at hn
    exact h2 n (Nat.lt_of_floor_lt (by omega))

lemma psi1_eq_sum_max {t : ℝ} {N : ℕ} (hN : ⌊t⌋₊ ≤ N) :
    psi1 t = ∑ n ∈ Finset.range (N + 1), (Λ n : ℝ) * max (t - n) 0 :=
  sum_range_floor_eq t hN _ _ (by simp)
    (fun n _ hn => by rw [max_eq_left (by linarith)])
    (fun n hn => by rw [max_eq_right (by linarith), mul_zero])

lemma psi_eq_sum_range (t : ℝ) : ψ t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (Λ n : ℝ) := by
  rw [psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]



theorem psi1_continuous : Continuous psi1 := by
  rw [continuous_iff_continuousAt]
  intro t
  have hF : Continuous fun s : ℝ =>
      ∑ n ∈ Finset.range (⌊t⌋₊ + 1 + 1), (Λ n : ℝ) * max (s - n) 0 := by
    fun_prop
  refine hF.continuousAt.congr ?_
  have ht : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact (psi1_eq_sum_max (Nat.le_of_lt ((Nat.floor_lt' (by omega)).mpr hs))).symm

/-- `Ψ₁` has right derivative `ψ(t)` everywhere. -/
theorem psi1_hasDerivWithinAt (t : ℝ) : HasDerivWithinAt psi1 (ψ t) (Set.Ioi t) t := by
  set m := ⌊t⌋₊ with hm
  set A := ∑ n ∈ Finset.range (m + 1), (Λ n : ℝ)
  set B := ∑ n ∈ Finset.range (m + 1), (Λ n : ℝ) * n
  have hψ : ψ t = A := psi_eq_sum_range t
  have hG : HasDerivAt (fun s => A * s - B) A t := by
    simpa using ((hasDerivAt_id t).const_mul A).sub_const B
  rw [hψ]
  have htm : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have heq : ∀ s, t ≤ s → s < (m : ℝ) + 1 → psi1 s = A * s - B := by
    intro s hts hs
    have hfl : ⌊s⌋₊ = m := le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr (by push_cast; exact hs)))
      (Nat.floor_le_floor hts)
    simp only [psi1, hfl, A, B, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq t le_rfl htm)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htm)] with s hs1 hs2
  exact heq s (le_of_lt hs1) hs2

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
  norm_num

theorem psi1_bound (hB : Psi1NatBound) {t : ℝ} (ht : 16 ≤ t) :
    |psi1 t - t ^ 2 / 2| ≤ t ^ ((3 : ℝ) / 2) / 20 + 4 * t := by
  have ht0 : 0 ≤ t := by linarith
  set m := ⌊t⌋₊ with hm
  have hmt : (m : ℝ) ≤ t := Nat.floor_le ht0
  have htm : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  set l := t - m with hl
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 := by linarith
  have h1 : psi1 t = ∑ n ∈ Finset.range (m + 1), (Λ n : ℝ) * (t - n) := rfl
  have h2 : psi1 m = ∑ n ∈ Finset.range (m + 1), (Λ n : ℝ) * (m - n) := by
    simp [psi1]
  have h3 : psi1 ((m : ℝ) + 1) = ∑ n ∈ Finset.range (m + 1), (Λ n : ℝ) * ((m : ℝ) + 1 - n) := by
    have e : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, psi1, Nat.floor_natCast, Finset.sum_range_succ, sub_self, mul_zero, add_zero]
  have hinterp : psi1 t = (1 - l) * psi1 m + l * psi1 ((m : ℝ) + 1) := by
    rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hl]; ring
  have em := hB m hm1
  have em1 := hB (m + 1) (by omega)
  push_cast at em1
  rw [rpow_three_halves hm0] at em
  rw [rpow_three_halves (by positivity)] at em1
  rw [rpow_three_halves ht0]
  set a := √t with ha
  set b := √(t + 1) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = t := Real.sq_sqrt ht0
  have hb2 : b ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
  have hcm : √(m : ℝ) ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hcm1 : √((m : ℝ) + 1) ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hba : b ≤ a + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have ha4 : 4 ≤ a := by nlinarith
  have hat : a ≤ t := by nlinarith
  set X := (t + 1) * b / 20 + 3 * (t + 1) with hX
  have hX1 : (m : ℝ) * √(m : ℝ) ≤ (t + 1) * b :=
    mul_le_mul (by linarith) hcm (Real.sqrt_nonneg _) (by linarith)
  have hX2 : ((m : ℝ) + 1) * √((m : ℝ) + 1) ≤ (t + 1) * b :=
    mul_le_mul (by linarith) hcm1 (Real.sqrt_nonneg _) (by linarith)
  have hem : |psi1 m - (m : ℝ) ^ 2 / 2| ≤ X := em.trans (by rw [hX]; linarith)
  have hem1 : |psi1 ((m : ℝ) + 1) - ((m : ℝ) + 1) ^ 2 / 2| ≤ X := em1.trans (by rw [hX]; linarith)
  have key : psi1 t - t ^ 2 / 2 = (1 - l) * (psi1 m - (m : ℝ) ^ 2 / 2)
      + l * (psi1 ((m : ℝ) + 1) - ((m : ℝ) + 1) ^ 2 / 2) + l * (1 - l) / 2 := by
    rw [hinterp]; simp only [hl]; ring
  obtain ⟨a1, a2⟩ := abs_le.mp hem
  obtain ⟨b1, b2⟩ := abs_le.mp hem1
  have p1 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 1 - l)
  have p2 := mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ 1 - l)
  have p3 := mul_le_mul_of_nonneg_left b2 hl0
  have p4 := mul_le_mul_of_nonneg_left b1 hl0
  have hfin : X + 1 / 8 ≤ t * a / 20 + 4 * t := by
    have := mul_le_mul_of_nonneg_left hba (by linarith : (0 : ℝ) ≤ t + 1)
    rw [hX]; linarith
  have hq1 : 0 ≤ l * (1 - l) / 2 := by have := mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ 1 - l); linarith
  have hq2 : l * (1 - l) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (l - 1 / 2)]
  rw [key, abs_le]
  generalize psi1 (m : ℝ) = P0 at p1 p2 ⊢
  generalize psi1 ((m : ℝ) + 1) = P1 at p3 p4 ⊢
  clear_value X a l
  constructor
  · linarith only [p1, p2, p3, p4, hfin, hq1, hq2]
  · linarith only [p1, p2, p3, p4, hfin, hq1, hq2]







end Robin

end

section


/-! # The zero sum `Σ m_ρ/|ρ|²` under GRH (Hadamard at `s = 1` and `s = 0`) -/

namespace LLS

open Complex Erdos985 Erdos985.Analytic

variable {N : ℕ} [NeZero N]

/-- On the critical line, `Re (1/(1 − ρ) + 1/ρ) = 1/|ρ|²`. -/
lemma re_pair_one_eq {ρ : ℂ} (hρ : ρ.re = 1 / 2) (m : ℕ) :
    ((m : ℂ) * (1 / (1 - ρ) + 1 / ρ)).re = (m : ℝ) / ‖ρ‖ ^ 2 := by
  obtain ⟨a, γ⟩ := ρ
  simp only at hρ
  subst hρ
  rw [← Complex.normSq_eq_norm_sq]
  simp [normSq_apply]
  have h : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [h]
  have h1 : (0 : ℝ) < 2⁻¹ * 2⁻¹ + γ * γ := by nlinarith [mul_self_nonneg γ]
  field_simp
  ring

/-- Under GRH, `Σ_ρ m_ρ/|ρ|² = log N + Re D(1, χ) + Re D(1, χ⁻¹)` (LLS (2.4): `= 2|Re B(χ)|`). -/
theorem Z2_eq (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) ∧
    Z2 χ = Real.log N + (D χ 1).re + (D χ⁻¹ 1).re := by
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  obtain ⟨-, b, H⟩ := hadamard_logDeriv (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)
  set f := DirichletCharacter.completedLFunction χ with hf
  have h1 : f 1 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hi1 : DirichletCharacter.completedLFunction χ⁻¹ 1 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi) (by simp)
  have h0 : f 0 ≠ 0 := completedLFunction_zero_ne_zero χ hχ hprim
  obtain ⟨sA, eA⟩ := H 1 h1
  obtain ⟨-, eB⟩ := H 0 h0
  have hB0 : ∑' ρ : {ρ : ℂ // f ρ = 0}, (analyticOrderNatAt f ρ : ℂ) * (1 / (0 - ρ) + 1 / ρ)
      = 0 := by
    refine (tsum_congr fun ρ => ?_).trans tsum_zero
    rw [zero_sub, one_div_neg_eq_neg_one_div, neg_add_cancel, mul_zero]
  rw [hB0, add_zero] at eB
  have hFE := ZeroSumAux.logDeriv_functional_equation hprim hχ (s := 1) hi1
  rw [sub_self] at hFE
  have hval : ∑' ρ : {ρ : ℂ // f ρ = 0}, (analyticOrderNatAt f ρ : ℂ) * (1 / (1 - ρ) + 1 / ρ)
      = D χ 1 + (Real.log N + D χ⁻¹ 1) := by
    unfold D
    rw [← hFE, ← hf, eA, eB]; ring
  have hcrit : ∀ ρ : {ρ : ℂ // f ρ = 0}, (ρ : ℂ).re = 1 / 2 :=
    fun ρ => completedLFunction_zero_re hGRH hprim hχ ρ.2
  have hre := Complex.reCLM.hasSum sA.hasSum
  have hterm : (fun ρ : {ρ : ℂ // f ρ = 0} =>
      Complex.reCLM ((analyticOrderNatAt f ρ : ℂ) * (1 / (1 - (ρ : ℂ)) + 1 / ρ)))
      = fun ρ : {ρ : ℂ // f ρ = 0} => (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
    funext ρ
    exact re_pair_one_eq (hcrit ρ) _
  rw [hterm, hval] at hre
  refine ⟨hre.summable, ?_⟩
  unfold Z2
  rw [← hf, hre.tsum_eq]
  simp only [Complex.reCLM_apply, add_re, ofReal_re]
  ring


end LLS

end

section



/-! # LLS Lemma 2.2: the log-weighted explicit formula for a primitive character, under GRH

The identity `S(x,χ) = −Σ_ρ m_ρ (x^ρ − 1)/ρ² − D(0, χ) log x + Γ̃(x)` is
`LLS.LogAux.log_explicit_formula` (`LLS/Analytic/Log/Identity.lean`); the gamma term is bounded
in `LLS/Analytic/Log/Gamma.lean`, the Perron and residue formulas for `x^s/s²` are in
`LLS/Analytic/Log/Perron.lean`. -/

namespace LLS

open Complex Erdos985 Erdos985.Analytic

variable {N : ℕ} [NeZero N]


end LLS

end

section


/-! # The principal log-weighted sum under RH, by summation by parts from erdos-985

Write `T(N) = Σ_{n<N} Λ(n)(N − n)`, so `T(N+1) − T(N) = ψ(N)` and, by erdos-985's principal
bound, `T(N) ≥ G(N) = N²/2 − N√N/20 − 3N` for `N ≥ 1`. With `a_N = log(N+1) − log N`,
`Σ_{n≤x} Λ(n) log(x/n) = Σ_{N<x} ψ(N) a_N`. Summation by parts against the decreasing `a_N`
and `F = T − G ≥ 0` (`F(1) = 2.55`) reduces the claim to the elementary
`(G(N+1) − G(N)) a_N ≥ 1 − 3a_N − (3/20)(√(N+1) − √N) − (3/20)(1/√N − 1/√(N+1))`.
-/

namespace LLS

open ArithmeticFunction Erdos985 Finset

/-- `a_N = log(N+1) − log N`. -/
noncomputable def aN (N : ℕ) : ℝ := Real.log ((N : ℝ) + 1) - Real.log N

lemma aN_zero : aN 0 = 0 := by simp [aN]

lemma aN_nonneg (N : ℕ) : 0 ≤ aN N := by
  unfold aN
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : Real.log N ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast hN) (by linarith)
    linarith

lemma aN_anti {N : ℕ} (hN : 1 ≤ N) : aN (N + 1) ≤ aN N := by
  unfold aN
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  rw [← Real.log_div (by positivity) (by positivity), ← Real.log_div (by positivity) h0.ne']
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff₀ (by positivity) h0]
  nlinarith

lemma aN_le {N : ℕ} (hN : 1 ≤ N) : aN N ≤ 1 / N := by
  unfold aN
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.log_div (by positivity) h0.ne']
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N + 1) / N by positivity)
  have e : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
  linarith

lemma aN_ge {N : ℕ} (hN : 1 ≤ N) : 2 / (2 * N + 1) ≤ aN N := by
  unfold aN
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  set y : ℝ := 1 / (2 * N + 1)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h := Real.sum_range_le_log_div hy0 hy1 1
  simp only [range_one, sum_singleton, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h
  have e : (1 + y) / (1 - y) = ((N : ℝ) + 1) / N := by
    simp only [y]; field_simp; ring
  rw [e, Real.log_div (by positivity) h0.ne'] at h
  simp only [y] at h
  have : 2 / (2 * (N : ℝ) + 1) = 2 * (1 / (2 * N + 1)) := by ring
  linarith

/-- Termwise bound for the `√`-part: with `u = √N`, `v = √(N+1)`,
`(v³ − u³)/u² ≤ 3(v − u) + 3(1/u − 1/v)`. -/
lemma cube_diff_le {u v : ℝ} (hu : 1 ≤ u) (hv : v ^ 2 = u ^ 2 + 1) (hv0 : 0 < v) :
    (v ^ 3 - u ^ 3) / u ^ 2 ≤ 3 * (v - u) + 3 * (1 / u - 1 / v) := by
  have hu0 : 0 < u := by linarith
  have hvu : u < v := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have key : 0 ≤ (3 * (v - u) * u ^ 2 * v + 3 * (v - u) * u) - (v ^ 3 - u ^ 3) * v := by
    -- (v³−u³)v − 3(v−u)u²v = (v−u)²(v+2u)v and (v−u)(v+u) = 1
    have h1 : (v - u) * (v + u) = 1 := by nlinarith
    have : (v ^ 3 - u ^ 3) * v - 3 * (v - u) * u ^ 2 * v = (v - u) ^ 2 * (v + 2 * u) * v := by ring
    have h2 : (v - u) ^ 2 * (v + 2 * u) * v ≤ 3 * (v - u) * u := by
      have hvu0 : 0 < v - u := by linarith
      -- (v−u)(v+2u)v ≤ 3u ⟸ (v+2u)v ≤ 3u(v+u)
      have h3 : (v + 2 * u) * v ≤ 3 * u * (v + u) := by nlinarith
      have : (v - u) ^ 2 * (v + 2 * u) * v = (v - u) * ((v - u) * ((v + 2 * u) * v)) := by ring
      rw [this]
      have h4 : (v - u) * ((v + 2 * u) * v) ≤ 3 * u := by
        calc (v - u) * ((v + 2 * u) * v) ≤ (v - u) * (3 * u * (v + u)) :=
              mul_le_mul_of_nonneg_left h3 hvu0.le
          _ = 3 * u * ((v - u) * (v + u)) := by ring
          _ = 3 * u := by rw [h1, mul_one]
      have := mul_le_mul_of_nonneg_left h4 hvu0.le
      linarith
    linarith
  have e : (3 * (v - u) + 3 * (1 / u - 1 / v)) * u ^ 2 - (v ^ 3 - u ^ 3)
      = ((3 * (v - u) * u ^ 2 * v + 3 * (v - u) * u) - (v ^ 3 - u ^ 3) * v) / v := by
    field_simp
  have := div_nonneg key hv0.le
  linarith

/-- `Σ_{n ≤ x} Λ(n) log(x/n) = Σ_{N<x} ψ(N) a_N`. -/
lemma psiLog_eq (x : ℕ) :
    ∑ n ∈ range (x + 1), (Λ n : ℝ) * Real.log ((x : ℝ) / n)
      = ∑ N ∈ range x, (∑ n ∈ range (N + 1), (Λ n : ℝ)) * aN N := by
  have h1 : ∀ y : ℕ, ∑ n ∈ range (y + 1), (Λ n : ℝ) * Real.log ((y : ℝ) / n)
      = ∑ n ∈ range (y + 1), (Λ n : ℝ) * (Real.log y - Real.log n) := by
    intro y
    refine sum_congr rfl fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have hy : y ≠ 0 := by have := mem_range.1 hn; omega
      rw [Real.log_div (by exact_mod_cast hy) (by exact_mod_cast hn0.ne')]
  rw [h1]
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ (fun N => (∑ n ∈ range (N + 1), (Λ n : ℝ)) * aN N), ← ih,
      sum_range_succ (fun n => (Λ n : ℝ) * (Real.log ((x + 1 : ℕ) : ℝ) - Real.log n)),
      sub_self, mul_zero, add_zero, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [aN]; push_cast; ring

/-- `T(N) = Σ_{n<N} Λ(n)(N − n)`. -/
noncomputable def TN (N : ℕ) : ℝ := ∑ n ∈ range N, (Λ n : ℝ) * ((N : ℝ) - n)

lemma TN_succ (N : ℕ) : TN (N + 1) - TN N = ∑ n ∈ range (N + 1), (Λ n : ℝ) := by
  unfold TN
  rw [sum_range_succ, sum_range_succ (fun n => (Λ n : ℝ))]
  have : ∑ n ∈ range N, (Λ n : ℝ) * (((N + 1 : ℕ) : ℝ) - n)
      = ∑ n ∈ range N, (Λ n : ℝ) * ((N : ℝ) - n) + ∑ n ∈ range N, (Λ n : ℝ) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun n _ => ?_; push_cast; ring
  rw [this]; push_cast; ring

/-- `G(N) = N²/2 − N√N/20 − 3N`. -/
noncomputable def GN (N : ℕ) : ℝ := (N : ℝ) ^ 2 / 2 - N * √(N : ℝ) / 20 - 3 * N

lemma GN_le_TN (hGRH : DirichletLNonvanishingRightOfHalf) {N : ℕ} (hN : 1 ≤ N) :
    GN N ≤ TN N := by
  have h := (abs_le.1 (Analytic.bach_principal_of_GRH hGRH N hN)).1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : TN N = N * ∑ n ∈ range N, (Λ n : ℝ) * (1 - (n : ℝ) / N) := by
    unfold TN; rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; field_simp
  rw [e]
  unfold GN
  have := mul_le_mul_of_nonneg_left (show (N : ℝ) / 2 - √(N : ℝ) / 20 - 3
    ≤ ∑ n ∈ range N, (Λ n : ℝ) * (1 - (n : ℝ) / N) by linarith) hN0.le
  nlinarith

/-- Summation by parts, lower bound. -/
lemma abel_ge (F a : ℕ → ℝ) (ha0 : a 0 = 0) (hF : ∀ N, 1 ≤ N → 0 ≤ F N)
    (ha : ∀ N, 1 ≤ N → a (N + 1) ≤ a N) (k : ℕ) :
    F (k + 2) * a (k + 1) - F 1 * a 1 ≤ ∑ N ∈ range (k + 2), (F (N + 1) - F N) * a N := by
  induction k with
  | zero =>
    simp [sum_range_succ, ha0]
    linarith [show (F 2 - F 1) * a 1 + F 1 * a 1 = F 2 * a 1 by ring]
  | succ k ih =>
    rw [sum_range_succ]
    have h1 := hF (k + 2) (by omega)
    have h2 := ha (k + 1) (by omega)
    have h3 : 0 ≤ F (k + 2) * (a (k + 1) - a (k + 2)) := mul_nonneg h1 (by linarith)
    have e : k + 1 + 1 = k + 2 := rfl
    simp only [e] at *
    nlinarith

/-- `Σ_{n ≤ x} Λ(n) log(x/n) ≥ x − (3/20)√x − 3 log x − 3` under GRH, from
`Erdos985.Analytic.bach_principal_of_GRH` by Abel summation. -/
theorem psiLog_ge (hGRH : DirichletLNonvanishingRightOfHalf) (x : ℕ) (hx : 1 ≤ x) :
    (x : ℝ) - 3 / 20 * √(x : ℝ) - 3 * Real.log x - 3
      ≤ ∑ n ∈ Finset.range (x + 1), (Λ n : ℝ) * Real.log ((x : ℝ) / n) := by
  have hlog2 := Real.log_two_lt_d9
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · have : x = 1 := by omega
    subst this
    simp [sum_range_succ]
    norm_num
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
  rw [psiLog_eq]
  set F : ℕ → ℝ := fun N => TN N - GN N
  have hsplit : ∑ N ∈ range (k + 2), (∑ n ∈ range (N + 1), (Λ n : ℝ)) * aN N
      = ∑ N ∈ range (k + 2), (GN (N + 1) - GN N) * aN N
        + ∑ N ∈ range (k + 2), (F (N + 1) - F N) * aN N := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun N _ => ?_
    rw [← TN_succ]; simp only [F]; ring
  rw [hsplit]
  -- the Abel part
  have hab := abel_ge F aN aN_zero (fun N hN => by simp only [F]; linarith [GN_le_TN hGRH hN])
    (fun N hN => aN_anti hN) k
  have hF1 : F 1 = 51 / 20 := by simp [F, TN, GN]; norm_num
  have ha1 : aN 1 = Real.log 2 := by simp [aN]; norm_num
  have hFx : 0 ≤ F (k + 2) * aN (k + 1) :=
    mul_nonneg (by simp only [F]; linarith [GN_le_TN hGRH (N := k + 2) (by omega)]) (aN_nonneg _)
  rw [hF1, ha1] at hab
  -- the G part
  have hG : ((k + 2 : ℕ) : ℝ) - 1 - 3 * Real.log ((k + 2 : ℕ) : ℝ) - 3 / 20 * √((k + 2 : ℕ) : ℝ)
      ≤ ∑ N ∈ range (k + 2), (GN (N + 1) - GN N) * aN N := by
    rw [sum_range_succ' _ (k + 1), aN_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ range (k + 1),
        1 - 3 * (Real.log ((j + 1 : ℕ) + 1 : ℝ) - Real.log ((j + 1 : ℕ) : ℝ))
          - 3 / 20 * (√(((j + 1 : ℕ) : ℝ) + 1) - √((j + 1 : ℕ) : ℝ))
          - 3 / 20 * (1 / √((j + 1 : ℕ) : ℝ) - 1 / √(((j + 1 : ℕ) : ℝ) + 1))
        ≤ (GN (j + 1 + 1) - GN (j + 1)) * aN (j + 1) := by
      intro j _
      set N := j + 1 with hNdef
      have hN : 1 ≤ N := by omega
      have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      set u := √(N : ℝ)
      set v := √((N : ℝ) + 1)
      have hu : 1 ≤ u := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hN0
      have hu2 : u ^ 2 = N := Real.sq_sqrt (by linarith)
      have hv2 : v ^ 2 = N + 1 := Real.sq_sqrt (by linarith)
      have hv0 : 0 < v := Real.sqrt_pos.2 (by linarith)
      have hvu : u ≤ v := Real.sqrt_le_sqrt (by linarith)
      have hcube := cube_diff_le hu (by rw [hv2, hu2]) hv0
      have hG : GN (N + 1) - GN N = ((N : ℝ) + 1 / 2) - 3 - (v ^ 3 - u ^ 3) / 20 := by
        unfold GN
        have e1 : (((N + 1 : ℕ) : ℝ)) * √((N + 1 : ℕ) : ℝ) = v ^ 3 := by
          push_cast; rw [pow_succ, hv2]
        have e2 : (N : ℝ) * √(N : ℝ) = u ^ 3 := by rw [pow_succ, hu2]
        rw [e1, e2]; push_cast; ring
      have ha1 := aN_ge hN
      have ha2 := aN_le hN
      have ha0 := aN_nonneg N
      have hd0 : 0 ≤ v ^ 3 - u ^ 3 := by nlinarith [pow_le_pow_left₀ (by linarith) hvu 3]
      have hhalf : 1 ≤ ((N : ℝ) + 1 / 2) * aN N := by
        have := mul_le_mul_of_nonneg_left ha1 (show (0 : ℝ) ≤ N + 1 / 2 by positivity)
        rw [show ((N : ℝ) + 1 / 2) * (2 / (2 * N + 1)) = 1 by field_simp] at this
        exact this
      have hcub : (v ^ 3 - u ^ 3) * aN N ≤ (v ^ 3 - u ^ 3) / u ^ 2 := by
        rw [hu2, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left ha2 hd0
      have haeq : aN N = Real.log ((N : ℝ) + 1) - Real.log N := rfl
      rw [hG]
      have : (((N : ℝ) + 1 / 2) - 3 - (v ^ 3 - u ^ 3) / 20) * aN N
          = ((N : ℝ) + 1 / 2) * aN N - 3 * aN N - (v ^ 3 - u ^ 3) * aN N / 20 := by ring
      rw [this, ← haeq]
      linarith
    refine le_trans ?_ (sum_le_sum hterm)
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have t1 := Finset.sum_range_sub (fun j : ℕ => Real.log ((j + 1 : ℕ) : ℝ)) (k + 1)
    have t2 := Finset.sum_range_sub (fun j : ℕ => √((j + 1 : ℕ) : ℝ)) (k + 1)
    have t3 := Finset.sum_range_sub (fun j : ℕ => 1 / √((j + 1 : ℕ) : ℝ)) (k + 1)
    simp only [Nat.cast_add, Nat.cast_one, zero_add, Real.log_one, Real.sqrt_one,
      div_one] at t1 t2 t3 ⊢
    have e1 : ∑ j ∈ range (k + 1), (Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1))
        = Real.log ((k : ℝ) + 1 + 1) := by rw [t1]; simp
    have e2 : ∑ j ∈ range (k + 1), (√((j : ℝ) + 1 + 1) - √((j : ℝ) + 1))
        = √((k : ℝ) + 1 + 1) - 1 := by rw [t2]
    have e3 : ∑ j ∈ range (k + 1), (1 / √((j : ℝ) + 1) - 1 / √((j : ℝ) + 1 + 1))
        = 1 - 1 / √((k : ℝ) + 1 + 1) := by
      have h := congrArg Neg.neg t3
      rw [← Finset.sum_neg_distrib] at h
      convert h using 1
      · exact sum_congr rfl fun j _ => by ring
      · ring
    rw [e1, e2, e3, sum_const, card_range, nsmul_eq_mul, mul_one]
    have : 0 ≤ 1 / √((k : ℝ) + 1 + 1) := by positivity
    push_cast
    simp only [show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring] at *
    linarith
  push_cast at hG hab hFx ⊢
  nlinarith

end LLS

end

section


/-!
# Losses from integers not prime to `q`

If a character `φ` mod `f ∣ q` takes the value `1` on every `n ≤ x` prime to `q`, then a
`Λ`-weighted sum `Σ_{n ≤ x} Λ(n) w(n) Re φ(n)` falls short of `Σ_{n ≤ x} Λ(n) w(n)` only through
prime powers `p^k ≤ x` with `p ∣ q`: once if `p ∣ f` (there `φ = 0`) and at most twice if
`p ∤ f` (there `Re φ ≥ −1`).
-/

namespace LLS

open ArithmeticFunction Finset

/-- The prime powers of `p` up to `x`. -/
def ppF (x p : ℕ) : Finset ℕ := (range (x + 1)).filter fun n => IsPrimePow n ∧ n.minFac = p

/-- A weighted `Λ`-sum over `n ≤ x` with `P n` is bounded by the prime-power fibres over `S`,
provided every prime power `n ≤ x` with `P n` has its prime in `S`. -/
lemma sum_le_sum_ppF (x : ℕ) (P : ℕ → Prop) [DecidablePred P] (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ≤ x, 0 ≤ w n) (hS : ∀ n ≤ x, P n → IsPrimePow n → n.minFac ∈ S) :
    ∑ n ∈ (range (x + 1)).filter P, (Λ n : ℝ) * w n
      ≤ ∑ p ∈ S, ∑ n ∈ ppF x p, (Λ n : ℝ) * w n := by
  classical
  set T := ((range (x + 1)).filter P).filter IsPrimePow
  have h1 : ∑ n ∈ (range (x + 1)).filter P, (Λ n : ℝ) * w n = ∑ n ∈ T, (Λ n : ℝ) * w n := by
    simp only [T]
    rw [sum_filter (s := (range (x + 1)).filter P)]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · rw [vonMangoldt_apply, ite_eq_right h]; simp
  rw [h1, ← sum_fiberwise_of_maps_to (g := Nat.minFac) (t := S)]
  · refine sum_le_sum fun p _ => ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun n hn _ => ?_
    · intro n hn
      simp only [T, mem_filter, mem_range] at hn
      simp only [ppF, mem_filter, mem_range]
      exact ⟨hn.1.1.1, hn.1.2, hn.2⟩
    · simp only [ppF, mem_filter, mem_range] at hn
      exact mul_nonneg vonMangoldt_nonneg (hw n (Nat.lt_succ_iff.1 hn.1))
  · intro n hn
    simp only [T, mem_filter, mem_range] at hn
    exact hS n (Nat.lt_succ_iff.1 hn.1.1) hn.1.2 hn.2

/-- The loss lemma. -/
theorem sum_re_ge {f q : ℕ} (φ : DirichletCharacter ℂ f) (_hfq : f ∣ q) (hq : q ≠ 0) (x : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n ≤ x, 0 ≤ w n) (h1 : ∀ n ≤ x, n.Coprime q → φ n = 1) :
    ∑ n ∈ range (x + 1), (Λ n : ℝ) * w n
        - ∑ p ∈ q.primeFactors, ∑ n ∈ ppF x p, (Λ n : ℝ) * w n
        - ∑ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ f), ∑ n ∈ ppF x p, (Λ n : ℝ) * w n
      ≤ ∑ n ∈ range (x + 1), (Λ n : ℝ) * w n * (φ n).re := by
  classical
  have hcopf : ∀ n : ℕ, φ n ≠ 0 → n.Coprime f := fun n hn => by
    have hu : IsUnit (n : ZMod f) := by
      by_contra h
      exact hn (MulChar.map_nonunit φ h)
    exact (ZMod.isUnit_iff_coprime n f).1 hu
  set E₁ := ∑ n ∈ (range (x + 1)).filter (fun n => ¬ n.Coprime q), (Λ n : ℝ) * w n
  set E₂ := ∑ n ∈ (range (x + 1)).filter (fun n : ℕ => ¬ n.Coprime q ∧ φ (n : ZMod f) ≠ 0),
    (Λ n : ℝ) * w n
  have hterm : ∑ n ∈ range (x + 1), (Λ n : ℝ) * w n - E₁ - E₂
      ≤ ∑ n ∈ range (x + 1), (Λ n : ℝ) * w n * (φ n).re := by
    simp only [E₁, E₂]
    rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun n hn => ?_
    have hnx : n ≤ x := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have hlw : 0 ≤ (Λ n : ℝ) * w n := mul_nonneg vonMangoldt_nonneg (hw n hnx)
    by_cases hc : n.Coprime q
    · rw [h1 n hnx hc]; simp [hc]
    · have hnorm : ‖φ n‖ ≤ 1 := DirichletCharacter.norm_le_one φ _
      have hre1 : -1 ≤ (φ n).re := by
        have := Complex.abs_re_le_norm (φ n)
        rw [abs_le] at this; linarith
      by_cases h0 : φ n = 0
      · simp only [hc, h0, not_false_eq_true, true_and, ne_eq, not_true_eq_false, ite_true,
          ite_false, Complex.zero_re, mul_zero, sub_zero]
        linarith
      · simp only [hc, h0, not_false_eq_true, true_and, ne_eq, ite_true]
        nlinarith [mul_le_mul_of_nonneg_left hre1 hlw]
  have hE₁ : E₁ ≤ ∑ p ∈ q.primeFactors, ∑ n ∈ ppF x p, (Λ n : ℝ) * w n := by
    refine sum_le_sum_ppF x _ _ w hw fun n _ hc hpp => ?_
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    rw [Nat.Prime.pow_minFac hr hk.ne', Nat.mem_primeFactors]
    refine ⟨hr, ?_, hq⟩
    by_contra hd
    exact hc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).2 hd))
  have hE₂ : E₂ ≤ ∑ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ f),
      ∑ n ∈ ppF x p, (Λ n : ℝ) * w n := by
    refine sum_le_sum_ppF x _ _ w hw fun n _ hc hpp => ?_
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    rw [Nat.Prime.pow_minFac hr hk.ne']
    simp only [mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hr, ?_, hq⟩, ?_⟩
    · by_contra hd
      exact hc.1 (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).2 hd))
    · intro hd
      have hcop := hcopf _ hc.2
      have : r.Coprime f := Nat.Coprime.coprime_dvd_left (dvd_pow_self r hk.ne') hcop
      exact (Nat.Prime.coprime_iff_not_dvd hr).1 this hd
  linarith

/-- `log f + Σ_{p ∣ q, p ∤ f} log p ≤ log q` for `f ∣ q`. -/
theorem log_add_sum_log_le {f q : ℕ} (hfq : f ∣ q) (hq : q ≠ 0) :
    Real.log f + ∑ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ f), Real.log p ≤ Real.log q := by
  classical
  set R := q.primeFactors.filter (fun p => ¬ p ∣ f)
  have hf0 : f ≠ 0 := fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ hfq))
  have hRpos : ∀ p ∈ R, (p : ℝ) ≠ 0 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos
    positivity
  have hcop : f.Coprime (∏ p ∈ R, p) := Nat.Coprime.prod_right fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
    exact ((Nat.Prime.coprime_iff_not_dvd hpp).2 (mem_filter.1 hp).2).symm
  have hdvd : f * ∏ p ∈ R, p ∣ q :=
    hcop.mul_dvd_of_dvd_of_dvd hfq
      ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q))
  have hle : ((f * ∏ p ∈ R, p : ℕ) : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdvd
  have hf0' : (0 : ℝ) < f := by exact_mod_cast Nat.pos_of_ne_zero hf0
  have hP0 : (0 : ℝ) < ∏ p ∈ R, (p : ℝ) := prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos
    positivity
  rw [← Real.log_prod hRpos, ← Real.log_mul hf0'.ne' hP0.ne']
  refine Real.log_le_log (by positivity) ?_
  simpa using hle

end LLS

end

section







/-!
# The key inequality (LLS §3, proof of Theorem 1.1)

Let `χ ≠ 1` be a character mod `q` with `χ(n) = 1` for all `n ≤ x` prime to `q`, and let `ψ`
(mod `f ∣ q`) be the primitive character inducing it. Write `L_q = Σ_{p ∣ q} ℓ(p)` and
`L_R = Σ_{p ∣ q, p ∤ f} ℓ(p)` for the prime-power losses (`llp` for the weight `log(x/n)`,
`lcp` for `(1/n)(1 − n/x)`). Symmetrising over `ψ` and `ψ⁻¹`, the four analytic lemmas give,
with `Z = Σ_ρ m_ρ/|ρ|² ≥ 0` and `l_f = log f`:

* (LLS Lemma 2.3) `Z (1 + 1/x − 2/√x) ≤ l_f (1 − 1/x) − 2 (log x − 2 − Lc_q − Lc_R) + 2 E(x)`;
* (LLS Lemma 2.2) `x − (3/20)√x − 3 log x − 3 − Ll_q − Ll_R
     ≤ (√x + 1) Z + ((l_f + Z)/2) log x − ½ log π · log x + Ẽ(x)`;

and `l_f + Σ_{p ∣ q, p ∤ f} log p ≤ log q`. The numerical part shows these are incompatible.
-/

namespace LLS

open Complex ArithmeticFunction Finset Erdos985

/-- `Σ_{p^k ≤ x} Λ(p^k) log(x/p^k)`. -/
noncomputable def llp (x p : ℕ) : ℝ := ∑ n ∈ ppF x p, (Λ n : ℝ) * Real.log ((x : ℝ) / n)

/-- `Σ_{p^k ≤ x} Λ(p^k)/p^k (1 − p^k/x)`. -/
noncomputable def lcp (x p : ℕ) : ℝ := ∑ n ∈ ppF x p, (Λ n : ℝ) * (1 / (n : ℝ) * (1 - (n : ℝ) / x))

lemma log_div_nonneg {x n : ℕ} (hn : n ≤ x) : 0 ≤ Real.log ((x : ℝ) / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · apply Real.log_nonneg
    rw [le_div_iff₀ (by exact_mod_cast hn0)]
    simpa using (show (n : ℝ) ≤ x by exact_mod_cast hn)

lemma ces_weight_nonneg {x n : ℕ} (hn : n ≤ x) : 0 ≤ 1 / (n : ℝ) * (1 - (n : ℝ) / x) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  have : (n : ℝ) / x ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hx0)]; exact_mod_cast hn
  have : 0 ≤ 1 / (n : ℝ) := by positivity
  nlinarith

lemma re_logSum_eq {M : ℕ} (φ : DirichletCharacter ℂ M) (x : ℕ) :
    (logSum φ x).re = ∑ n ∈ range (x + 1), (Λ n : ℝ) * Real.log ((x : ℝ) / n) * (φ n).re := by
  rw [logSum, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  have : (Λ n : ℂ) * φ n * (Real.log ((x : ℝ) / n) : ℂ)
      = (((Λ n : ℝ) * Real.log ((x : ℝ) / n) : ℝ) : ℂ) * φ n := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]



end LLS

end

section


/-!
# From the key inequality to a single numerical budget `Φ(x, log q) ≤ 0`

Bounds for the prime-power losses (LLS Lemma 3.1, sharpened):
`llp x p ≤ (log x − (log p)/2)²/2` and `lcp x p ≤ log p/(p − 1)`, both `0` for `p > x`.

Writing `K = (√x + 1 + ½ log x)/(1 + 1/x − 2/√x)`, `κ = K(1 − 1/x) + ½ log x` and
`β = (log x)²/(2 log 17) + 2K/16`, a prime `p ∣ q` with `p ≥ 17` costs at most `β log p`, and the
primes below `17` are listed explicitly. The key inequality then gives `Φ(x, log q) ≤ 0` for the
explicit function `Φ` below (when `β ≤ κ`); the numerical files show `Φ > 0`.
-/

namespace LLS

open Real Finset ArithmeticFunction

/-! ### Prime-power losses -/

lemma ppF_subset (x p : ℕ) (hp : p.Prime) :
    ppF x p ⊆ (range (Nat.log p x)).image (fun k => p ^ (k + 1)) := by
  intro n hn
  simp only [ppF, mem_filter, mem_range] at hn
  obtain ⟨hnx, hpp, hmin⟩ := hn
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
  have hrp : r = p := by rw [← hmin, Nat.Prime.pow_minFac hr hk.ne']
  subst hrp
  refine mem_image.2 ⟨k - 1, mem_range.2 ?_, by congr 1; omega⟩
  have := Nat.le_log_of_pow_le hr.one_lt (Nat.lt_succ_iff.1 hnx)
  omega

lemma ppF_eq_empty {x p : ℕ} (hp : p.Prime) (hpx : x < p) : ppF x p = ∅ := by
  ext n
  simp only [ppF, mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
  intro hnx hpp hmin
  have hn0 : n ≠ 0 := by rintro rfl; exact not_isPrimePow_zero hpp
  have := Nat.minFac_le (Nat.pos_of_ne_zero hn0)
  omega

lemma sum_pow_loss (a l : ℝ) (K : ℕ) :
    ∑ k ∈ range K, a * (l - ((k : ℝ) + 1) * a)
      = (l - a / 2) ^ 2 / 2 - (l - ((K : ℝ) + 1 / 2) * a) ^ 2 / 2 := by
  induction K with
  | zero => simp; ring
  | succ K ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_geom_inv (p : ℝ) (hp : 1 < p) (K : ℕ) :
    ∑ k ∈ range K, (1 / p) ^ (k + 1) = (1 - (1 / p) ^ K) / (p - 1) := by
  have hp0 : p - 1 ≠ 0 := by linarith
  have hp1 : p ≠ 0 := by linarith
  have hr : 1 / p * p = 1 := by field_simp
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, div_add' _ _ _ hp0, div_left_inj' hp0, pow_succ]
    linear_combination ((1 / p) ^ K) * hr

lemma image_sum_eq {x p : ℕ} (hp : p.Prime) (g : ℕ → ℝ) :
    ∑ n ∈ (range (Nat.log p x)).image (fun k => p ^ (k + 1)), g n
      = ∑ k ∈ range (Nat.log p x), g (p ^ (k + 1)) := by
  refine sum_image fun a _ b _ h => ?_
  have := Nat.pow_right_injective hp.two_le h
  omega

lemma pow_le_of_lt_log {x p k : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hk : k < Nat.log p x) :
    p ^ (k + 1) ≤ x :=
  (Nat.pow_le_pow_right hp.pos hk).trans (Nat.pow_log_le_self p (by omega))

theorem llp_le (x p : ℕ) (hp : p.Prime) (hx : 1 ≤ x) :
    llp x p ≤ (Real.log x - Real.log p / 2) ^ 2 / 2 := by
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hval : ∀ k < Nat.log p x, (Λ (p ^ (k + 1)) : ℝ) * Real.log ((x : ℝ) / ↑(p ^ (k + 1)))
      = Real.log p * (Real.log x - ((k : ℝ) + 1) * Real.log p) := by
    intro k _
    rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp, Real.log_div hx0.ne'
      (by exact_mod_cast (pow_pos hp.pos _).ne'), Nat.cast_pow, Real.log_pow]
    push_cast; ring
  calc llp x p ≤ ∑ n ∈ (range (Nat.log p x)).image (fun k => p ^ (k + 1)),
        (Λ n : ℝ) * Real.log ((x : ℝ) / n) := by
        refine sum_le_sum_of_subset_of_nonneg (ppF_subset x p hp) fun n hn _ => ?_
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hn
        exact mul_nonneg vonMangoldt_nonneg (log_div_nonneg
          (pow_le_of_lt_log hp hx (mem_range.1 hk)))
    _ = ∑ k ∈ range (Nat.log p x), Real.log p * (Real.log x - ((k : ℝ) + 1) * Real.log p) := by
        rw [image_sum_eq hp]
        exact sum_congr rfl fun k hk => hval k (mem_range.1 hk)
    _ ≤ (Real.log x - Real.log p / 2) ^ 2 / 2 := by
        rw [sum_pow_loss]
        nlinarith [sq_nonneg (Real.log x - ((Nat.log p x : ℝ) + 1 / 2) * Real.log p)]

theorem lcp_le (x p : ℕ) (hp : p.Prime) (hx : 1 ≤ x) :
    lcp x p ≤ Real.log p / ((p : ℝ) - 1) := by
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  calc lcp x p ≤ ∑ n ∈ (range (Nat.log p x)).image (fun k => p ^ (k + 1)),
        (Λ n : ℝ) * (1 / (n : ℝ) * (1 - (n : ℝ) / x)) := by
        refine sum_le_sum_of_subset_of_nonneg (ppF_subset x p hp) fun n hn _ => ?_
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hn
        exact mul_nonneg vonMangoldt_nonneg (ces_weight_nonneg
          (pow_le_of_lt_log hp hx (mem_range.1 hk)))
    _ = ∑ k ∈ range (Nat.log p x),
          (Λ (p ^ (k + 1)) : ℝ) * (1 / ((p ^ (k + 1) : ℕ) : ℝ) * (1 - ((p ^ (k + 1) : ℕ) : ℝ) / x)) :=
        image_sum_eq hp _
    _ ≤ ∑ k ∈ range (Nat.log p x), Real.log p * (1 / (p : ℝ)) ^ (k + 1) := by
        refine sum_le_sum fun k hk => ?_
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
        have hpk : (0 : ℝ) < ((p ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos _
        have h1 : 1 - ((p ^ (k + 1) : ℕ) : ℝ) / x ≤ 1 := by
          have : 0 ≤ ((p ^ (k + 1) : ℕ) : ℝ) / x := by positivity
          linarith
        have h2 : 0 ≤ 1 / ((p ^ (k + 1) : ℕ) : ℝ) := by positivity
        have e : (1 / (p : ℝ)) ^ (k + 1) = 1 / ((p ^ (k + 1) : ℕ) : ℝ) := by
          push_cast; rw [one_div_pow]
        rw [e]
        have := mul_le_mul_of_nonneg_left h1 h2
        nlinarith
    _ = Real.log p * ((1 - (1 / (p : ℝ)) ^ (Nat.log p x)) / ((p : ℝ) - 1)) := by
        rw [← mul_sum, sum_geom_inv _ hp1]
    _ ≤ Real.log p / ((p : ℝ) - 1) := by
        have h0 : 0 ≤ (1 / (p : ℝ)) ^ (Nat.log p x) := by positivity
        have hd : 0 < (p : ℝ) - 1 := by linarith
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hd]
        nlinarith

theorem llp_eq_zero {x p : ℕ} (hp : p.Prime) (hpx : x < p) : llp x p = 0 := by
  simp [llp, ppF_eq_empty hp hpx]

theorem lcp_eq_zero {x p : ℕ} (hp : p.Prime) (hpx : x < p) : lcp x p = 0 := by
  simp [lcp, ppF_eq_empty hp hpx]



/-! ### The budget -/
















end LLS

end

section




/-!
# Mertens' third theorem, upper bound, under RH, for `x ≥ 10^5`

robin-rh's `Robin.mertens_RH` gives
`Σ_{p≤x} c_p ≤ γ + log log x + (θ(x) − x)/(x log x) − ∫_x^∞ (θ(t) − t) w(t) dt`.
With `ψ(t) ≤ t + t^{3/4}`, `ψ(t) ≥ t − t^{3/4}` (robin-rh, `t ≥ 1000`, from `Psi1NatBound`) and
`ψ − θ ≤ 2√t log t` (Mathlib), for `log t ≥ log x ≥ 11` the integrand `(t − θ) w` is at most
`(12/11)/log x · t^{−5/4} + (24/11) t^{−3/2}`, which gives
`Σ_{p≤x} c_p ≤ γ + log log x + (59/11) x^{−1/4}/log x + (48/11) x^{−1/2}`.
-/

namespace LLS

open Real Chebyshev MeasureTheory Set Finset ArithmeticFunction






end LLS

end

section



/-!
# Bach's weighted explicit-formula bound under RH

The RH-only version of `Erdos985.Analytic.bach_principal_of_GRH`: for every natural `x ≥ 1`,
`|Σ_{n<x} Λ(n)(1 − n/x) − x/2| ≤ √x/20 + 3`.
The erdos-985 proof uses GRH only to place the zeros of `ξ` on the critical line; Mathlib's
`RiemannHypothesis` suffices for that.
-/

namespace Robin

open ArithmeticFunction

/-- The bound produced by the explicit formula; the hypothesis of the analytic part. -/
def BachBound : Prop :=
  ∀ x : ℕ, 1 ≤ x →
    |∑ n ∈ Finset.range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) - x / 2| ≤ √(x : ℝ) / 20 + 3

section RHAux

open Complex Erdos985.Analytic Erdos985.Analytic.PrincipalAux





end RHAux


/-- `BachBound` multiplied by `m`: the bound for `Ψ₁` at integers. -/
theorem psi1NatBound_of_bachBound (hB : BachBound) : Psi1NatBound := by
  intro m hm
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hS := hB m hm
  set S := ∑ n ∈ Finset.range m, (Λ n : ℝ) * (1 - (n : ℝ) / m)
  have hpsi : psi1 m = m * S := by
    unfold psi1
    rw [Nat.floor_natCast, Finset.sum_range_succ, sub_self, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
  have hpow : (m : ℝ) ^ ((3 : ℝ) / 2) = m * √(m : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add hm0, Real.rpow_one]
  rw [hpsi, hpow, show (m : ℝ) * S - (m : ℝ) ^ 2 / 2 = m * (S - m / 2) by ring, abs_mul,
    abs_of_pos hm0]
  calc (m : ℝ) * |S - m / 2| ≤ m * (√(m : ℝ) / 20 + 3) := mul_le_mul_of_nonneg_left hS hm0.le
    _ = _ := by ring


end Robin

end

section





/-! # Principal sums for Theorem 1.5

* `l1Sum1_le` (under GRH): `Σ_{n≤x} Λ(n)/(n log n) · log(x/n)/log x ≤ log log x + γ − 1 + 3/log x`
  for `x ≥ 10^5`. The sum is `Σ_{n≤x} Λ(n)/(n log n) − (1/log x) Σ_{n≤x} Λ(n)/n`; the first part
  is at most Mertens' `Σ_{p≤x} −log(1 − 1/p)`, bounded by `LLS.primeSum_cp_le` (robin-rh's
  `mertens_RH` with explicit tails, `Psi1NatBound` from erdos-985's principal bound); the second
  is at least `log x − 2` (`LLS.vonMangoldt_ces_ge`).
* `vonMangoldt_ces_le` (unconditional): `Σ_{n<x} Λ(n)/n (1 − n/x) ≤ log x − 1 + 1/x`.
-/

namespace LLS

open ArithmeticFunction Erdos985

/-- `Psi1NatBound` from GRH (via erdos-985's principal bound). -/
theorem psi1NatBound_of_GRH (hGRH : DirichletLNonvanishingRightOfHalf) : Robin.Psi1NatBound :=
  Robin.psi1NatBound_of_bachBound fun x hx => Erdos985.Analytic.bach_principal_of_GRH hGRH x hx




end LLS

end

section







/-!
# Assembly of the `L(1, χ)` bounds (LLS §5)

For `χ` primitive mod `q` and `x ≥ 2`, with `l = log x`, `U = Re Λ'/Λ(1, χ)`, `Z = Σ m_ρ/|ρ|²`
and `P₂(x) = Σ_{n<x} Λ(n)/n (1 − n/x)`:

* Lemma 2.5: `log |L(1,χ)| = Re l1Sum χ x − Re (L'/L)(1)/l + θ (Z/√x + 2/x)/l²`;
* `Re (L'/L)(1) = U − Re G(1)` (`D_one_eq`);
* Lemma 2.3 both ways: `−U(1 − 1/x) = Re S'(χ) + θ Z (1/√x + 1/x) − E`, with
  `E ∈ [EshiftLo x, Eshift x]` and `|Re S'(χ)| ≤ P₂(x)`;
* `Z (1 + 1/x − 2/√x) ≤ log q (1 − 1/x) + 2 P₂(x) + 2 Eshift x`.

The results are `log |L(1,χ)| ≤ l1Sum1 x + (upper)/l + …` and the matching lower bound.
-/

namespace LLS

open Complex ArithmeticFunction Erdos985 Erdos985.Analytic

variable {N : ℕ} [NeZero N]

/-- `P₂(x) = Σ_{n<x} Λ(n)/n (1 − n/x)`. -/
noncomputable def P2sum (x : ℕ) : ℝ := ∑ n ∈ Finset.range x, (Λ n : ℝ) / n * (1 - (n : ℝ) / x)






end LLS

end

section


/-!
# `L(1, χ)` bounds of the shape of LLS Theorem 1.5, with weaker constants

LLS Theorem 1.5 (`LLS.L1UpperBound`, `LLS.L1LowerBound` in `LLS/Statement.lean`, unchanged and not
proved here) has `2e^γ(log log q − log 2 + 1/2 + 1/log log q)` and
`(12e^γ/π²)(log log q − log 2 + 1/2 + 1/log log q + 14 log log q/log q)`. We prove, for `q ≥ 10¹⁰`,

* `‖L(1,χ)‖ ≤ 2 e^γ (log log q + C)` and `1/‖L(1,χ)‖ ≤ 2 e^γ (log log q + C)` with `C = 5`.

The leading constant of the upper bound is LLS's; the lower bound has `2e^γ` instead of
`12e^γ/π²` (we do not use LLS Lemma 5.1, the extremality of `χ(p) = −1`), and the additive
constants are weaker (we use a crude bound for the prime-power and principal sums).
-/

namespace LLS

open Erdos985 Erdos985.Analytic
open Real (exp log eulerMascheroniConstant)

/-- Upper bound of LLS Theorem 1.5's shape with additive constant `C`, for `q ≥ 10¹⁰`. -/
def L1UpperBoundWith (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], (10 : ℝ) ^ 10 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 2 * exp eulerMascheroniConstant * (log (log q) + C)



variable {N : ℕ} [NeZero N]



end LLS

end

section


/-!
# Interval evaluation of the budget `Φ`

`PhiLo` is `Φ(x, L)` with every transcendental quantity replaced by a rational bound in the
direction that makes it smaller: `s₁ ≤ √x ≤ s₂`, `l₁ ≤ log x ≤ l₂`, `L ≤ L₂`, the bounds
`log π > 1.1364`, `γ > 0.57688`, `π < 3.1416`, and bounds `[a_p, b_p]` for `log p`,
`p ∈ {2, 3, 5, 7, 11, 13, 17}`. `Phi_ge_PhiLo` proves `PhiLo ≤ Φ` under sign side-conditions
that are checked numerically together with `PhiLo > 0`.
-/

namespace LLS

open Real Finset

/-- Rational lower and upper bounds for `log p`, `p ∈ {2, 3, 5, 7, 11, 13, 17}`. -/
structure LogBounds where
  lo : ℕ → ℝ
  hi : ℕ → ℝ

/-- `log 2^k ≤ m log a` turns into a lower bound for `log a`. -/
lemma log_ge_of_pow (a k m : ℕ) (hm : 0 < m) (h : 2 ^ k ≤ a ^ m) :
    (k : ℝ) / m * 0.6931471803 ≤ Real.log a := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [zero_pow hm.ne'] at h
    · exact ha
  have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((a : ℝ) ^ m) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  have h2 := Real.log_two_gt_d9
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma log_le_of_pow (a k m : ℕ) (hm : 0 < m) (ha : 0 < a) (h : a ^ m ≤ 2 ^ k) :
    Real.log a ≤ (k : ℝ) / m * 0.6931471808 := by
  have h1 : Real.log ((a : ℝ) ^ m) ≤ Real.log ((2 : ℝ) ^ k) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h1
  have h2 := Real.log_two_lt_d9
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, le_div_iff₀ hmR]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]





/-! ### The lower bound -/

section
variable (x s₁ s₂ l₁ l₂ L₂ : ℝ)




end

end LLS

end

section



/-!
# The `L(1, χ)` bounds with explicit constants (numerical part)

With `x = 10^5` when `log² q < 10^5` and `x = ⌊log² q⌋` otherwise, the zero sum satisfies
`Z ≤ Zb = (log q + 2 log x)/(1 − 2/√x)` (`Z2_le_general`), and the `c` of
`log_norm_L1_le_c`/`neg_log_norm_L1_le_c` is at most `2.9 + 1.095 Zb/√x`. Then
`|L(1,χ)|^{±1} ≤ e^γ l e^{c/l} ≤ e^γ (l + c + c²/l)` with `l = log x`, which is at most
`2 e^γ (log log q + 5)` in both ranges.
-/

namespace LLS

open Erdos985 Erdos985.Analytic
open Real (exp log eulerMascheroniConstant)



/-! ### Numerical facts -/











end LLS

end

section


/-!
# Definitions for LLS Theorem 1.5 with the paper's constants

For a primitive `χ` mod `N` of parity `𝔞 ∈ {0, 1}`:

* `Gpar 𝔞 = Re G(1)`, `G(s) = −½ log π + ½ ψ((s + 𝔞)/2)` (`Erdos985.Analytic.gammaLogDeriv`);
* `G3par 𝔞 = Re G(3)`;
* `ELpar 𝔞 x ≤ Re(Γₛ(x) + (1 − 1/x) G(3)) ≤ EUpar 𝔞 x`, the gamma part of the shifted Cesàro
  formula (LLS Lemma 2.3's `−½(1 − 1/x) log π + E_𝔞(x)`), per parity;
* `Wsum χ x = Σ_{n ≤ x} Λ(n) χ(n) (1/(n log n) − 1/(x log x))`, the sum of LLS Lemma 5.1.
-/

namespace LLS.Sharp

open Real
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt


/-- `Re G(3)` for parity `𝔞`: `−½ log π + 1 − log 2 − γ/2` (even), `−½ log π + ½ − γ/2` (odd). -/
noncomputable def G3par (a : ℕ) : ℝ :=
  if a = 0 then -(1 / 2) * log π + 1 - log 2 - eulerMascheroniConstant / 2
  else -(1 / 2) * log π + 1 / 2 - eulerMascheroniConstant / 2

/-- Lower bound for the gamma part of the shifted Cesàro formula, parity `𝔞`. -/
noncomputable def ELpar (a : ℕ) (x : ℝ) : ℝ :=
  if a = 0 then (1 - 1 / x) / 3 - (1 - 1 / x - 1 / x * log x) - 1 / 3 + (1 - 1 / x) * G3par 0
  else -(1 / 2) + (1 - 1 / x) * G3par 1

/-- Upper bound for the gamma part of the shifted Cesàro formula, parity `𝔞`. -/
noncomputable def EUpar (a : ℕ) (x : ℝ) : ℝ :=
  if a = 0 then
    (1 - 1 / x) / 3 - (1 - 1 / x - 1 / x * log x) - 1 / 3 + 3 / 2 * (1 / x) + (1 - 1 / x) * G3par 0
  else (3 * (1 / x) - 1) / 2 + (1 - 1 / x) * G3par 1


end LLS.Sharp

end

section


/-!
# Numerical part of LLS Theorem 1.5: the one-variable functions

With `l = log x`, `u = 1/l` and `y = 1/√x`, the bounds of `LLS.Sharp.Assembly`, after the prime
sums are estimated (`LLS.Sharp.Principal`, `LLS.Sharp.Lemma51`), become

* upper: `log ‖L(1,χ)‖ ≤ log l + γ + FUu 𝔞 u y`,
* lower: `−log ‖L(1,χ)‖ ≤ log l + γ − log ζ(2) + HLu 𝔞 u y + E`,

where `E` is the error of the prime-by-prime estimate. Both functions are `u + 2u² + y·Q` for an
explicit `Q` (`FUu_eq`, `HLu_eq`). The targets are `log(1 + V(u))` and `log(1 + V(u) + Zz)`,
`V(u) = u + 4u²/(1 + 2u log 2)`, and `log(1 + w) ≥ 2w/(2 + w)` turns everything into rational
inequalities.
-/

namespace LLS.Sharp

open Real

/-! ### Constants -/

lemma log_pi_lt : Real.log π < 1.1448 := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have h1 : Real.exp 1.1448 = Real.exp 1 * Real.exp 0.1448 := by
    rw [← Real.exp_add]; norm_num
  have h2 : (1 : ℝ) + 0.1448 + 0.1448 ^ 2 / 2 + 0.1448 ^ 3 / 6 ≤ Real.exp 0.1448 := by
    have := Real.sum_le_exp_of_nonneg (x := 0.1448) (by norm_num) 4
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have h3 := Real.exp_one_gt_d9
  have h4 := Real.pi_lt_d4
  rw [h1]
  nlinarith

/-- The numerical constants, with the precision used below. -/
lemma consts :
    0.57688 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.5774 ∧
      1.144 < Real.log π ∧ Real.log π < 1.1448 ∧
      0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Erdos985.Analytic.DigammaAux.eulerMascheroniConstant_gt,
    Erdos985.Analytic.PrincipalAux.eulerMascheroniConstant_lt',
    Erdos985.Analytic.PrincipalAux.log_pi_gt', log_pi_lt, Real.log_two_gt_d9,
    Real.log_two_lt_d9⟩

/-! ### The functions -/














/-! ### Logarithm -/


end LLS.Sharp

end

section


/-!
# The gamma part of the shifted Cesàro formula, per parity

`ELpar 𝔞 x ≤ Re(Γₛ(x) + (1 − 1/x) G(3)) ≤ EUpar 𝔞 x` and `Re G(1) = Gpar 𝔞`.

For the even upper bound, each tail term `tau x m` (`m = 2k + 3`) is at most
`(1/(m+2) − 1/m) + (1/x)(1/(m−1) − 1/(m+2))`; the first parts telescope to `−1/3` and the second
are at most `(3/2)/((k+1)(k+2))`, which sum to `3/2`.
-/

namespace LLS.Sharp.AssemblyAux

open Complex Erdos985.Analytic Erdos985.Analytic.BoundsAux LLS.ShiftAux

variable {N : ℕ} [NeZero N]

lemma core_odd_sharp (y p K : ℝ) (hp0 : 0 ≤ p) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    (1 - y) / (2 + (2 * (K + 1) + 1)) - (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1))
      + 1 / (2 * (K + 1) + 1) - y / (2 * (K + 1) + 1 - 1))
      ≤ -(1 / (2 * K + 3) - 1 / (2 * K + 3 + 2)) + y * (3 / 2) * (1 / ((K + 1) * (K + 2))) := by
  have h1 : 2 * K + 3 ≠ 0 := by intro h; linarith
  have h2 : 2 * K + 5 ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  rw [← sub_nonneg]
  have e : -(1 / (2 * K + 3) - 1 / (2 * K + 3 + 2)) + y * (3 / 2) * (1 / ((K + 1) * (K + 2)))
      - ((1 - y) / (2 + (2 * (K + 1) + 1)) - (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1))
        + 1 / (2 * (K + 1) + 1) - y / (2 * (K + 1) + 1 - 1)))
      = p / ((2 * K + 3) * (2 * K + 2)) + y * (3 * (K + 3)) / (2 * (K + 1) * (K + 2) * (2 * K + 5)) := by
    field_simp
    ring
  rw [e]
  positivity

lemma tau_le_odd_sharp (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    tau x (2 * (k + 1) + 1) ≤ -(1 / (2 * (k : ℝ) + 3) - 1 / (2 * (k : ℝ) + 3 + 2))
      + 1 / x * (3 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hm0 : 2 * (k + 1) + 1 ≠ 0 := by omega
  have hm1 : 2 * (k + 1) + 1 ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  have hy0 : 0 < 1 / x := by positivity
  have := core_odd_sharp (1 / x) ((1 / x) ^ (2 * (k + 1) + 1)) k (by positivity) hy0.le
    (Nat.cast_nonneg k)
  push_cast
  exact this


/-- `ELpar 𝔞 x ≤ Re(Γₛ(x) + (1 − 1/x) G(3)) ≤ EUpar 𝔞 x`. -/
theorem gamma_shift_bounds (χ : DirichletCharacter ℂ N) (x : ℕ) (hx : 1 ≤ x) :
    LLS.Sharp.ELpar (parity χ) x ≤ (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3).re ∧
      (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3).re
        ≤ LLS.Sharp.EUpar (parity χ) x := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : 0 < 1 / (x : ℝ) := by positivity
  have hfac : (1 - 1 / (x : ℂ)) = ((1 - 1 / (x : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [gammaPartS_eq χ x hx, hfac, ← Complex.ofReal_tsum, add_re, ofReal_re, re_ofReal_mul,
    re_gammaLogDeriv_three]
  unfold LLS.Sharp.ELpar LLS.Sharp.EUpar LLS.Sharp.G3par
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (parity_le_one χ) with h | h
  · rw [h]
    simp only [↓reduceIte, add_zero]
    have hS := (tsum_tau_bound x hx1 1 le_rfl).1
    have hS' : Summable (fun k : ℕ => tau x (2 * k + 1)) := by simpa using hS
    rw [hS'.tsum_eq_zero_add]
    have hg : Summable (fun k : ℕ => tau x (2 * (k + 1) + 1)) :=
      (summable_nat_add_iff (f := fun k : ℕ => tau x (2 * k + 1)) 1).mpr hS'
    have ht := (LLS.hasSum_tele 3 (by norm_num)).neg
    have hge : -(1 / 3 : ℝ) ≤ ∑' k : ℕ, tau x (2 * (k + 1) + 1) := by
      refine hasSum_le (fun k => ?_) ht hg.hasSum
      have := LLS.tau_ge_tele x hx1 (2 * (k + 1) + 1) (by omega)
      push_cast at this ⊢
      have e1 : (2 * ((k : ℝ) + 1) + 1 : ℝ) = 2 * k + 3 := by ring
      rw [e1] at this
      linarith
    have hle : ∑' k : ℕ, tau x (2 * (k + 1) + 1) ≤ -(1 / 3) + 1 / (x : ℝ) * (3 / 2) * 1 :=
      hasSum_le (fun k => tau_le_odd_sharp x hx1 k) hg.hasSum
        (ht.add (hasSum_u.mul_left (1 / (x : ℝ) * (3 / 2))))
    have ht1 : tau x (2 * 0 + 1)
        = (1 - 1 / (x : ℝ)) / 3 - (1 - 1 / (x : ℝ) - 1 / (x : ℝ) * Real.log x) := by
      simp [tau]
    rw [ht1]
    constructor <;> linarith
  · rw [h]
    simp only [one_ne_zero, ↓reduceIte]
    have hS := (tsum_tau_bound x hx1 0 (by norm_num)).1
    have hS' : Summable (fun k : ℕ => tau x (2 * k)) := by simpa using hS
    have hg : Summable (fun k : ℕ => tau x (2 * (k + 1))) :=
      (summable_nat_add_iff (f := fun k : ℕ => tau x (2 * k)) 1).mpr hS'
    have he : (fun k : ℕ => tau x (2 * k + 1 + 1)) = fun k : ℕ => tau x (2 * (k + 1)) := by
      funext k; congr 1
    rw [he]
    have ht := (LLS.hasSum_tele 2 (by norm_num)).neg
    have hge : -(1 / 2 : ℝ) ≤ ∑' k : ℕ, tau x (2 * (k + 1)) := by
      refine hasSum_le (fun k => ?_) ht hg.hasSum
      have := LLS.tau_ge_tele x hx1 (2 * (k + 1)) (by omega)
      push_cast at this ⊢
      have e1 : (2 * ((k : ℝ) + 1) : ℝ) = 2 * k + 2 := by ring
      rw [e1] at this
      linarith
    have hle : ∑' k : ℕ, tau x (2 * (k + 1)) ≤ (3 * (1 / (x : ℝ)) - 1) / 2 * 1 :=
      hasSum_le (fun k => tau_le_even x hx1 k) hg.hasSum
        (hasSum_u.mul_left ((3 * (1 / (x : ℝ)) - 1) / 2))
    constructor <;> nlinarith

end LLS.Sharp.AssemblyAux

end

section



/-!
# Absolute values of the gamma parts

* `LLS.Thm14.norm_logGamma_le`: the gamma part `Γ̃(x) = Γ̃_part(x) + G(2) log x` of the
  log-weighted explicit formula is real, and with `l = log x ≥ 4`, `0 ≤ λ`:
  `|½ λ l + Γ̃(x)| ≤ ½ l max(λ − 3, l + 2) + 5/4`. Here `Γ̃ = −l²/2 − (½ log π + γ/2) l + [0, ½]`
  for even characters and `Γ̃ = −(½ log π + γ/2 + log 2) l + [0, 5/4]` for odd ones.
* `LLS.Thm14.norm_shiftGamma_le`: the gamma part of the shifted Cesàro formula is real, so its
  norm is at most `max |E_L| |E_U|`.
-/

namespace LLS.Thm14

open Complex Erdos985.Analytic Erdos985.Analytic.BoundsAux LLS.ShiftAux

variable {N : ℕ} [NeZero N]

/-- `G(2)` per parity. -/
noncomputable def G2par (a : ℕ) : ℝ :=
  if a = 0 then -(1 / 2) * Real.log Real.pi - Real.eulerMascheroniConstant / 2
  else -(1 / 2) * Real.log Real.pi + 1 - Real.log 2 - Real.eulerMascheroniConstant / 2

omit [NeZero N] in
lemma gammaLogDeriv_two_eq (χ : DirichletCharacter ℂ N) :
    gammaLogDeriv χ 2 = ((G2par (parity χ) : ℝ) : ℂ) := by
  unfold gammaLogDeriv G2par
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (parity_le_one χ) with h | h
  · rw [h]
    have e : ((2 : ℂ) + ((0 : ℕ) : ℂ)) / 2 = 1 := by norm_num
    rw [e, Complex.digamma_one]
    simp only [↓reduceIte]
    push_cast; ring
  · rw [h]
    have e : ((2 : ℂ) + ((1 : ℕ) : ℂ)) / 2 = 1 / 2 + 1 := by norm_num
    have hs : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    rw [e, digamma_apply_add_one _ hs, digamma_one_half]
    have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by norm_num)]; norm_num
    rw [hlog]
    simp only [one_ne_zero, ↓reduceIte]
    push_cast; ring

omit [NeZero N] in
lemma gammaLogDeriv_three_eq (χ : DirichletCharacter ℂ N) :
    gammaLogDeriv χ 3 = ((LLS.Sharp.G3par (parity χ) : ℝ) : ℂ) := by
  unfold gammaLogDeriv LLS.Sharp.G3par
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (parity_le_one χ) with h | h
  · rw [h]
    have e : ((3 : ℂ) + ((0 : ℕ) : ℂ)) / 2 = 1 / 2 + 1 := by norm_num
    have hs : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    rw [e, digamma_apply_add_one _ hs, digamma_one_half]
    have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (by norm_num)]; norm_num
    rw [hlog]
    simp only [↓reduceIte]
    push_cast; ring
  · rw [h]
    have e : ((3 : ℂ) + ((1 : ℕ) : ℂ)) / 2 = 1 + 1 := by norm_num
    have hs : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    rw [e, digamma_apply_add_one _ hs, Complex.digamma_one]
    simp only [one_ne_zero, ↓reduceIte]
    push_cast; ring

lemma norm_eq_abs_re {z : ℂ} (hz : z.im = 0) : ‖z‖ = |z.re| := by
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [this, Complex.norm_real, Real.norm_eq_abs]; simp

/-- The shifted gamma part is real. -/
lemma im_shiftGamma (χ : DirichletCharacter ℂ N) (x : ℕ) (hx : 1 ≤ x) :
    (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3).im = 0 := by
  rw [gammaPartS_eq χ x hx, gammaLogDeriv_three_eq, ← Complex.ofReal_tsum,
    show (1 - 1 / (x : ℂ)) = ((1 - 1 / (x : ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_im]

theorem norm_shiftGamma_le (χ : DirichletCharacter ℂ N) (x : ℕ) (hx : 1 ≤ x) :
    ‖gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3‖
      ≤ max |LLS.Sharp.ELpar (parity χ) x| |LLS.Sharp.EUpar (parity χ) x| := by
  rw [norm_eq_abs_re (im_shiftGamma χ x hx)]
  obtain ⟨h1, h2⟩ := LLS.Sharp.AssemblyAux.gamma_shift_bounds χ x hx
  rw [abs_le']
  constructor
  · exact h2.trans ((le_abs_self _).trans (le_max_right _ _))
  · have := neg_abs_le (LLS.Sharp.ELpar (parity χ) x)
    have := le_max_left |LLS.Sharp.ELpar (parity χ) x| |LLS.Sharp.EUpar (parity χ) x|
    linarith

lemma ltau_bounds (y : ℝ) (hy : 1 ≤ y) (m : ℕ) (hm : m ≠ 0) :
    Real.log y / (2 + m) - Real.log y / m ≤ LogAux.ltau y m ∧
      LogAux.ltau y m ≤ Real.log y / (2 + m) - Real.log y / m + 1 / (m : ℝ) ^ 2 := by
  simp only [LogAux.ltau, hm, ↓reduceIte]
  have h0 : 0 ≤ 1 / y ^ m := by positivity
  have h1 : 1 / y ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  constructor
  · have : 0 ≤ (1 - 1 / y ^ m) / (m : ℝ) ^ 2 := div_nonneg (by linarith) hm2.le
    linarith
  · have : (1 - 1 / y ^ m) / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hm2.le
    linarith

/-- Bounds for `Σ_k ltau(x, 2k + 𝔞)`. -/
lemma tsum_ltau_bounds (x : ℝ) (hx : 1 ≤ x) (a : ℕ) (ha : a ≤ 1)
    (hs : Summable fun k : ℕ => LogAux.ltau x (2 * k + a)) :
    (a = 0 → -(Real.log x) ^ 2 / 2 ≤ ∑' k : ℕ, LogAux.ltau x (2 * k + a) ∧
        ∑' k : ℕ, LogAux.ltau x (2 * k + a) ≤ -(Real.log x) ^ 2 / 2 + 1 / 2) ∧
      (a = 1 → -(Real.log x) ≤ ∑' k : ℕ, LogAux.ltau x (2 * k + a) ∧
        ∑' k : ℕ, LogAux.ltau x (2 * k + a) ≤ -(Real.log x) + 5 / 4) := by
  set l := Real.log x
  have hl : 0 ≤ l := Real.log_nonneg hx
  have hrest := (summable_nat_add_iff (f := fun k : ℕ => LogAux.ltau x (2 * k + a)) 1).mpr hs
  rw [hs.tsum_eq_zero_add]
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · subst h0
    have e0 : LogAux.ltau x (2 * 0 + 0) = l / 2 - l ^ 2 / 2 := by simp [LogAux.ltau, l]
    rw [e0]
    have ht := (LLS.hasSum_tele 2 (by norm_num)).mul_left (-l)
    have hu := (hasSum_u).mul_left (1 / 2 : ℝ)
    have hlo : -l * (1 / 2) ≤ ∑' k : ℕ, LogAux.ltau x (2 * (k + 1) + 0) := by
      refine hasSum_le (fun k => ?_) ht hrest.hasSum
      have hm : 2 * (k + 1) + 0 ≠ 0 := by omega
      have := (ltau_bounds x hx _ hm).1
      have e : (((2 * (k + 1) + 0 : ℕ)) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [e] at this
      have e2 : -l * (1 / (2 * (k : ℝ) + 2) - 1 / (2 * (k : ℝ) + 2 + 2))
          = l / (2 + (2 * (k : ℝ) + 2)) - l / (2 * (k : ℝ) + 2) := by ring
      rw [e2]; exact this
    have hhi : ∑' k : ℕ, LogAux.ltau x (2 * (k + 1) + 0) ≤ -l * (1 / 2) + 1 / 2 * 1 := by
      refine hasSum_le (fun k => ?_) hrest.hasSum (ht.add hu)
      have hm : 2 * (k + 1) + 0 ≠ 0 := by omega
      have := (ltau_bounds x hx _ hm).2
      have e : (((2 * (k + 1) + 0 : ℕ)) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [e] at this
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have h3 : 1 / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      have e2 : -l * (1 / (2 * (k : ℝ) + 2) - 1 / (2 * (k : ℝ) + 2 + 2))
          = l / (2 + (2 * (k : ℝ) + 2)) - l / (2 * (k : ℝ) + 2) := by ring
      show _ ≤ _ + _
      rw [e2]; linarith
    constructor <;> nlinarith
  · subst h1
    have e0 : LogAux.ltau x (2 * 0 + 1) = l / 3 - l + (1 - 1 / x) := by
      simp [LogAux.ltau, l]; norm_num
    rw [e0]
    have hx0 : 0 < x := by linarith
    have hx1 : 0 ≤ 1 / x := by positivity
    have hx2 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
    have ht := (LLS.hasSum_tele 3 (by norm_num)).mul_left (-l)
    have hu := (hasSum_u).mul_left (1 / 4 : ℝ)
    have hlo : -l * (1 / 3) ≤ ∑' k : ℕ, LogAux.ltau x (2 * (k + 1) + 1) := by
      refine hasSum_le (fun k => ?_) ht hrest.hasSum
      have hm : 2 * (k + 1) + 1 ≠ 0 := by omega
      have := (ltau_bounds x hx _ hm).1
      have e : (((2 * (k + 1) + 1 : ℕ)) : ℝ) = 2 * (k : ℝ) + 3 := by push_cast; ring
      rw [e] at this
      have e2 : -l * (1 / (2 * (k : ℝ) + 3) - 1 / (2 * (k : ℝ) + 3 + 2))
          = l / (2 + (2 * (k : ℝ) + 3)) - l / (2 * (k : ℝ) + 3) := by ring
      rw [e2]; exact this
    have hhi : ∑' k : ℕ, LogAux.ltau x (2 * (k + 1) + 1) ≤ -l * (1 / 3) + 1 / 4 * 1 := by
      refine hasSum_le (fun k => ?_) hrest.hasSum (ht.add hu)
      have hm : 2 * (k + 1) + 1 ≠ 0 := by omega
      have := (ltau_bounds x hx _ hm).2
      have e : (((2 * (k + 1) + 1 : ℕ)) : ℝ) = 2 * (k : ℝ) + 3 := by push_cast; ring
      rw [e] at this
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have h3 : 1 / (2 * (k : ℝ) + 3) ^ 2 ≤ 1 / 4 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      have e2 : -l * (1 / (2 * (k : ℝ) + 3) - 1 / (2 * (k : ℝ) + 3 + 2))
          = l / (2 + (2 * (k : ℝ) + 3)) - l / (2 * (k : ℝ) + 3) := by ring
      show _ ≤ _ + _
      rw [e2]; linarith
    constructor <;> nlinarith

/-- `|½ λ l + Γ̃(x)| ≤ ½ l max(λ − 3, l + 2) + 5/4` for `l = log x ≥ 4`, `λ ≥ 0`. -/
theorem norm_logGamma_le (χ : DirichletCharacter ℂ N) (x : ℕ) (hx : 1 ≤ x) (lf : ℝ)
    (hlf : 0 ≤ lf) (hl4 : 4 ≤ Real.log x) :
    ‖((1 / 2 * lf * Real.log x : ℝ) : ℂ)
        + (LogAux.lgammaPart χ x + gammaLogDeriv χ 2 * (Real.log x : ℂ))‖
      ≤ 1 / 2 * Real.log x * max (lf - 3) (Real.log x + 2) + 5 / 4 := by
  obtain ⟨hs, he⟩ := LogAux.lgammaPart_eq χ x hx
  rw [he, gammaLogDeriv_two_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  obtain ⟨hE, hO⟩ := tsum_ltau_bounds (x : ℝ) hx1 (parity χ) (parity_le_one χ) hs
  set l := Real.log x
  set T := ∑' k : ℕ, LogAux.ltau x (2 * k + parity χ)
  obtain ⟨g1, g2, p1, p2, l1, l2⟩ := LLS.Sharp.consts
  have hm1 := le_max_left (lf - 3) (l + 2)
  have hm2 := le_max_right (lf - 3) (l + 2)
  rw [abs_le]
  unfold G2par
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (parity_le_one χ) with h | h
  · obtain ⟨t1, t2⟩ := hE h
    rw [h]; simp only [↓reduceIte]
    constructor <;> nlinarith
  · obtain ⟨t1, t2⟩ := hO h
    rw [h]; simp only [one_ne_zero, ↓reduceIte]
    constructor <;> nlinarith

end LLS.Thm14

end

section


/-!
# `Re D(1, χ⁻¹) = Re D(1, χ)`

`χ⁻¹(n) = conj χ(n)`, so `L(s, χ⁻¹) = conj L(conj s, χ)` on `Re s > 1`, hence everywhere by the
identity theorem; the derivative at `1` is the conjugate as well. The gamma factor depends only
on the parity, and `χ⁻¹` has the parity of `χ`.
-/

namespace LLS.Sharp.AssemblyAux

open Complex ComplexConjugate Erdos985.Analytic

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma parity_inv (χ : DirichletCharacter ℂ N) : parity χ⁻¹ = parity χ := by
  have h : χ⁻¹.Even ↔ χ.Even := by
    unfold DirichletCharacter.Even
    rw [MulChar.inv_apply_eq_inv', inv_eq_one]
  unfold parity
  by_cases hc : χ.Even
  · simp only [hc, h.mpr hc, ite_true]
  · simp only [hc, mt h.mp hc, ite_false]

omit [NeZero N] in
lemma gammaLogDeriv_inv (χ : DirichletCharacter ℂ N) (s : ℂ) :
    gammaLogDeriv χ⁻¹ s = gammaLogDeriv χ s := by
  unfold gammaLogDeriv; rw [parity_inv]

omit [NeZero N] in
lemma LSeries_inv_eq_conj (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (fun n => χ⁻¹ n) s = conj (LSeries (fun n => χ n) (conj s)) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [LSeries.term_def]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false]
    rw [map_div₀]
    have harg : ((n : ℂ)).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]; exact Real.pi_pos.ne
    have h1 : (n : ℂ) ^ conj s = conj ((n : ℂ) ^ s) := by
      rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]
    have h2 : χ⁻¹ (n : ZMod N) = conj (χ n) := by
      rw [← MulChar.star_apply']; rfl
    rw [h1, Complex.conj_conj, h2]

lemma LFunction_inv_eq_conj {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ⁻¹ =
      conj ∘ DirichletCharacter.LFunction χ ∘ conj := by
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  have hg : Differentiable ℂ (conj ∘ DirichletCharacter.LFunction χ ∘ conj) := by
    intro z
    have := ((DirichletCharacter.differentiable_LFunction hχ) (conj z)).conj_conj
    rwa [Complex.conj_conj] at this
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2)
    (fun z _ => (DirichletCharacter.differentiable_LFunction hχi).analyticAt z)
    (fun z _ => hg.analyticAt z) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by norm_num)] with w hw
  have hw' : 1 < (conj w).re := by simpa using hw
  simp only [Function.comp_apply]
  rw [DirichletCharacter.LFunction_eq_LSeries _ hw, DirichletCharacter.LFunction_eq_LSeries _ hw',
    LSeries_inv_eq_conj]

lemma re_logDeriv_LFunction_inv {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    (deriv (DirichletCharacter.LFunction χ⁻¹) 1 / DirichletCharacter.LFunction χ⁻¹ 1).re
      = (deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1).re := by
  have hd : HasDerivAt (conj ∘ DirichletCharacter.LFunction χ ∘ conj)
      (conj (deriv (DirichletCharacter.LFunction χ) 1)) 1 := by
    have := ((DirichletCharacter.differentiable_LFunction hχ) 1).hasDerivAt.conj_conj
    rwa [map_one] at this
  rw [LFunction_inv_eq_conj hχ, hd.deriv]
  simp only [Function.comp_apply, map_one]
  rw [← map_div₀, Complex.conj_re]

/-- `Re D(1, χ⁻¹) = Re D(1, χ)` for `χ ≠ 1`. -/
theorem re_D_inv_one {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    (LLS.D χ⁻¹ 1).re = (LLS.D χ 1).re := by
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  rw [LLS.D_one_eq hχ, LLS.D_one_eq hχi, add_re, add_re, gammaLogDeriv_inv,
    re_logDeriv_LFunction_inv hχ]

end LLS.Sharp.AssemblyAux

end

section


/-!
# LLS Lemma 2.3 in the paper's form, and `Re l1Sum + Re S'/log x = Re W`

With `Γ = Re(Γₛ(x) + (1 − 1/x) G(3))` and `y = 1/√x`, the exact identity
`Re S' = −U − (log N + V)/x − Re Zρ + Γ`, `|Re Zρ| ≤ Z y`, and `U = V = (Z − log N)/2` give
`Z (1 − y)² ≤ (1 − 1/x) log N − 2 Re S' + 2Γ ≤ Z (1 + y)²`.
-/

namespace LLS.Sharp.AssemblyAux

open Complex ArithmeticFunction Erdos985 Erdos985.Analytic LLS.ShiftAux

variable {N : ℕ} [NeZero N]

/-- `Z = log N + 2 Re D(1, χ)`. -/
lemma Z2_eq_two (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    LLS.Z2 χ = Real.log N + 2 * (LLS.D χ 1).re := by
  obtain ⟨-, hZ⟩ := LLS.Z2_eq hGRH hprim hχ
  rw [hZ, re_D_inv_one hχ]; ring

/-- LLS Lemma 2.3, both directions, with `U = V`. -/
theorem cesShift_two_sided (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℕ) (hx : 2 ≤ x) :
    LLS.Z2 χ * (1 - 1 / √(x : ℝ)) ^ 2
        ≤ (1 - 1 / (x : ℝ)) * Real.log N - 2 * (LLS.cesShift χ x).re
          + 2 * (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3).re ∧
      (1 - 1 / (x : ℝ)) * Real.log N - 2 * (LLS.cesShift χ x).re
          + 2 * (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3).re
        ≤ LLS.Z2 χ * (1 + 1 / √(x : ℝ)) ^ 2 := by
  have hx1 : 1 ≤ x := by omega
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  obtain ⟨Z, hZ, hZeq⟩ := zeroPart_eq hGRH hprim hχ x hx1
  have hid := shift_identity hGRH hprim hχ x hx1
  have hc3 := logDeriv_LFunction_eq hχ (s := 3) (by norm_num)
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  have hFE := ZeroSumAux.logDeriv_functional_equation hprim hχ (s := 1)
    (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi) (by norm_num))
  rw [sub_self] at hFE
  have hD0 : LLS.D χ 0 = -((Real.log N : ℂ) + LLS.D χ⁻¹ 1) := by
    unfold LLS.D; rw [← hFE]; ring
  have hmain : LLS.cesShift χ x = -LLS.D χ 1 + LLS.D χ 0 / x - Z
      + (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3) := by
    rw [hid, hZeq, hc3]
    unfold LLS.D
    ring
  have hre0 : (LLS.D χ 0 / (x : ℂ)).re = -(Real.log N + (LLS.D χ⁻¹ 1).re) / x := by
    rw [Complex.div_natCast_re, hD0, neg_re, add_re, ofReal_re]
  have hre : (LLS.cesShift χ x).re = -(LLS.D χ 1).re + (LLS.D χ 0 / (x : ℂ)).re - Z.re
      + (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3).re := by
    rw [hmain, add_re, sub_re, add_re, neg_re]
  rw [hre0, re_D_inv_one hχ] at hre
  have hZ2 := Z2_eq_two hGRH hprim hχ
  set Γ := (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3).re
  set U := (LLS.D χ 1).re
  set b := 1 / √(x : ℝ) with hb
  have hb2 : b ^ 2 = 1 / (x : ℝ) := by
    rw [hb, div_pow, Real.sq_sqrt hx0.le, one_pow]
  have hZb : Z2 χ / √(x : ℝ) = Z2 χ * b := by rw [hb]; ring
  have hZre : |Z.re| ≤ Z2 χ * b := (Complex.abs_re_le_norm Z).trans (hZb ▸ hZ)
  rw [abs_le] at hZre
  have hdiv : -(Real.log N + U) / (x : ℝ) = -(Real.log N + U) * b ^ 2 := by
    rw [hb2]; ring
  rw [hdiv] at hre
  have hkey : (1 - b ^ 2) * Real.log N - 2 * (LLS.cesShift χ x).re + 2 * Γ
      = Z2 χ * (1 + b ^ 2) + 2 * Z.re := by
    rw [hre, hZ2]; ring
  rw [← hb2]
  have e1 : Z2 χ * (1 - b) ^ 2 = Z2 χ * (1 + b ^ 2) - 2 * (Z2 χ * b) := by ring
  have e2 : Z2 χ * (1 + b) ^ 2 = Z2 χ * (1 + b ^ 2) + 2 * (Z2 χ * b) := by ring
  rw [e1, e2, hkey]
  constructor <;> linarith


end LLS.Sharp.AssemblyAux

end

section





/-!
# Absolute-value bounds for a primitive character under GRH

For `ψ` primitive and non-trivial mod `f`, with `V = ½ log f + D(1, ψ)` and
`V' = ½ log f + D(1, ψ⁻¹)` (LLS's `ξ'/ξ(1, ψ)` and `−ξ'/ξ(0, ψ)`):

* `LLS.Thm14.shift_complex`: `V + V'/x = ½ log f (1 − 1/x) − S'(x, ψ) − Z + Γₛ(x)`, `|Z| ≤ Z₂/√x`;
* `LLS.Thm14.maxV_le`: `max(|V|, |V'|)(1 − 1/x − 2/√x) ≤ ½ log f (1 − 1/x) + P₂(x) + |Γₛ|`;
* `LLS.Thm14.norm_logSum_le`: `|S(x, ψ)| ≤ (√x + 1) Z₂ + |V'| log x + ½ log x max(log f − 3,
  log x + 2) + 5/4`, from `S = −Σ_ρ m_ρ(x^ρ − 1)/ρ² + V' log x + (½ log f log x + Γ̃)`.
-/

namespace LLS.Thm14

open Complex ArithmeticFunction Erdos985 Erdos985.Analytic LLS.ShiftAux

variable {N : ℕ} [NeZero N]

lemma norm_cesShift_le {M : ℕ} (φ : DirichletCharacter ℂ M) (x : ℕ) :
    ‖LLS.cesShift φ x‖ ≤ LLS.P2sum x := by
  rw [LLS.cesShift]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hnx : n < x := Finset.mem_range.1 hn
  have hw : 0 ≤ (Λ n : ℝ) / n * (1 - (n : ℝ) / x) := by
    have : (n : ℝ) / x ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < x by omega))]; exact_mod_cast hnx.le
    have : 0 ≤ (Λ n : ℝ) / n := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    nlinarith
  have e : (Λ n : ℂ) * φ n / n * (1 - (n : ℂ) / x)
      = (((Λ n : ℝ) / n * (1 - (n : ℝ) / x) : ℝ) : ℂ) * φ n := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have := DirichletCharacter.norm_le_one φ n
  nlinarith

/-- The shift identity in complex form. -/
theorem shift_complex (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℕ) (hx : 1 ≤ x) :
    ∃ Z : ℂ, ‖Z‖ ≤ LLS.Z2 χ / √(x : ℝ) ∧
      ((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ 1
          + (((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ⁻¹ 1) / x
        = ((1 / 2 * Real.log N * (1 - 1 / (x : ℝ)) : ℝ) : ℂ) - LLS.cesShift χ x - Z
          + (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3) := by
  obtain ⟨Z, hZ, hZeq⟩ := zeroPart_eq hGRH hprim hχ x hx
  have hid := shift_identity hGRH hprim hχ x hx
  have hc3 := logDeriv_LFunction_eq hχ (s := 3) (by norm_num)
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  have hFE := ZeroSumAux.logDeriv_functional_equation hprim hχ (s := 1)
    (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi) (by norm_num))
  rw [sub_self] at hFE
  have hD0 : LLS.D χ 0 = -((Real.log N : ℂ) + LLS.D χ⁻¹ 1) := by
    unfold LLS.D; rw [← hFE]; ring
  have hmain : LLS.cesShift χ x = -LLS.D χ 1 + LLS.D χ 0 / x - Z
      + (gammaPartS χ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv χ 3) := by
    rw [hid, hZeq, hc3]
    unfold LLS.D
    ring
  refine ⟨Z, hZ, ?_⟩
  rw [hmain, hD0]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  push_cast
  field_simp
  ring

lemma Z2_eq_twoV (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    LLS.Z2 χ = 2 * (((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ 1).re := by
  rw [LLS.Sharp.AssemblyAux.Z2_eq_two hGRH hprim hχ, add_re, ofReal_re]; ring

lemma Z2_inv (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) : LLS.Z2 χ⁻¹ = LLS.Z2 χ := by
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  obtain ⟨-, hZ⟩ := LLS.Z2_eq hGRH hprim hχ
  obtain ⟨-, hZi⟩ := LLS.Z2_eq hGRH hprim.inv hχi
  rw [inv_inv] at hZi
  rw [hZi, hZ]; ring

/-- `max(|V|, |V'|) (1 − 1/x − 2/√x) ≤ ½ log f (1 − 1/x) + P₂(x) + G₀`. -/
theorem maxV_le (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℕ) (hx : 1 ≤ x) (G0 : ℝ)
    (hG : max |LLS.Sharp.ELpar (parity χ) x| |LLS.Sharp.EUpar (parity χ) x| ≤ G0) :
    max ‖((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ 1‖ ‖((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ⁻¹ 1‖
        * (1 - 1 / (x : ℝ) - 2 / √(x : ℝ))
      ≤ 1 / 2 * Real.log N * (1 - 1 / (x : ℝ)) + LLS.P2sum x + G0 := by
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  set V := ((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ 1
  set V' := ((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ⁻¹ 1
  set M := max ‖V‖ ‖V'‖
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hsx : 0 < √(x : ℝ) := Real.sqrt_pos.2 hx0
  have hG' : max |LLS.Sharp.ELpar (parity χ⁻¹) x| |LLS.Sharp.EUpar (parity χ⁻¹) x| ≤ G0 := by
    rwa [LLS.Sharp.AssemblyAux.parity_inv]
  -- one direction for a primitive character and its inverse
  have key : ∀ (φ : DirichletCharacter ℂ N), φ.IsPrimitive → φ ≠ 1 →
      max |LLS.Sharp.ELpar (parity φ) x| |LLS.Sharp.EUpar (parity φ) x| ≤ G0 →
      LLS.Z2 φ = LLS.Z2 χ →
      ‖((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D φ 1‖
        ≤ ‖((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D φ⁻¹ 1‖ / x
          + 1 / 2 * Real.log N * (1 - 1 / (x : ℝ)) + LLS.P2sum x + LLS.Z2 χ / √(x : ℝ) + G0 := by
    intro φ hp h1 hGφ hZ
    obtain ⟨Z, hZb, he⟩ := shift_complex hGRH hp h1 x hx
    have hV : ((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D φ 1
        = ((1 / 2 * Real.log N * (1 - 1 / (x : ℝ)) : ℝ) : ℂ) - LLS.cesShift φ x - Z
          + (gammaPartS φ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv φ 3)
          - (((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D φ⁻¹ 1) / x := by rw [← he]; ring
    rw [hV]
    have hlN : 0 ≤ 1 / 2 * Real.log N * (1 - 1 / (x : ℝ)) := by
      have : 1 / (x : ℝ) ≤ 1 := by rw [div_le_one hx0]; exact_mod_cast hx
      have := Real.log_natCast_nonneg N
      positivity
    have n1 := norm_cesShift_le φ x
    have n2 := norm_shiftGamma_le φ x hx
    have n3 : ‖(((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D φ⁻¹ 1) / (x : ℂ)‖
        = ‖((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D φ⁻¹ 1‖ / x := by
      rw [norm_div, Complex.norm_natCast]
    rw [hZ] at hZb
    calc _ ≤ ‖((1 / 2 * Real.log N * (1 - 1 / (x : ℝ)) : ℝ) : ℂ)‖ + ‖LLS.cesShift φ x‖ + ‖Z‖
          + ‖gammaPartS φ x + (1 - 1 / (x : ℂ)) * gammaLogDeriv φ 3‖
          + ‖(((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D φ⁻¹ 1) / (x : ℂ)‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          exact norm_sub_le _ _
      _ ≤ _ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlN, n3]
          linarith
  have k1 := key χ hprim hχ hG rfl
  have k2 := key χ⁻¹ hprim.inv hχi hG' (Z2_inv hGRH hprim hχ)
  rw [inv_inv] at k2
  have hZ2 : LLS.Z2 χ ≤ 2 * M := by
    rw [Z2_eq_twoV hGRH hprim hχ]
    have := Complex.re_le_norm V
    have := le_max_left ‖V‖ ‖V'‖
    linarith
  have hZx : LLS.Z2 χ / √(x : ℝ) ≤ 2 * M / √(x : ℝ) := div_le_div_of_nonneg_right hZ2 hsx.le
  have hMx : ∀ y : ℝ, y ≤ M → y / x ≤ M / x := fun y hy => div_le_div_of_nonneg_right hy hx0.le
  have h1 := hMx ‖V'‖ (le_max_right _ _)
  have h2 := hMx ‖V‖ (le_max_left _ _)
  have hM : M ≤ M / x + 1 / 2 * Real.log N * (1 - 1 / (x : ℝ)) + LLS.P2sum x
      + 2 * M / √(x : ℝ) + G0 := by
    rcases le_total ‖V‖ ‖V'‖ with h | h
    · rw [show M = ‖V'‖ from max_eq_right h]; rw [show M = ‖V'‖ from max_eq_right h] at h2 hZx
      linarith
    · rw [show M = ‖V‖ from max_eq_left h]; rw [show M = ‖V‖ from max_eq_left h] at h1 hZx
      linarith
  have e : M * (1 - 1 / (x : ℝ) - 2 / √(x : ℝ)) = M - M / x - 2 * M / √(x : ℝ) := by ring
  rw [e]; linarith

/-- `|S(x, ψ)| ≤ (√x + 1) Z₂ + |V'| log x + ½ log x max(log f − 3, log x + 2) + 5/4`. -/
theorem norm_logSum_le (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℕ) (hx : 1 ≤ x) (hl4 : 4 ≤ Real.log x) :
    ‖LLS.logSum χ x‖ ≤ (√(x : ℝ) + 1) * LLS.Z2 χ
      + ‖((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ⁻¹ 1‖ * Real.log x
      + (1 / 2 * Real.log x * max (Real.log N - 3) (Real.log x + 2) + 5 / 4) := by
  set Λf := DirichletCharacter.completedLFunction χ with hΛf
  obtain ⟨hS1, he⟩ := LogAux.log_explicit_formula hprim hχ x hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  obtain ⟨hsum_ε, -⟩ := hadamard_logDeriv (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)
  have hsq : Summable fun ρ : {ρ : ℂ // Λf ρ = 0} =>
      (analyticOrderNatAt Λf ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
    refine (hsum_ε 1 one_pos).congr fun ρ => ?_
    norm_num <;> rfl
  set Sz := ∑' ρ : {ρ : ℂ // Λf ρ = 0}, (analyticOrderNatAt Λf ρ : ℂ)
      * (((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ) ^ 2) with hSz
  have hterm : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, ‖(analyticOrderNatAt Λf ρ : ℂ)
      * (((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ) ^ 2)‖
        ≤ (√(x : ℝ) + 1) * ((analyticOrderNatAt Λf ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    intro ρ
    have hre := completedLFunction_zero_re hGRH hprim hχ ρ.2
    have hρ0 : (ρ : ℂ) ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
    have h1 : ‖(x : ℂ) ^ (ρ : ℂ) - 1‖ ≤ √(x : ℝ) + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, show (x : ℂ) = ((x : ℝ) : ℂ) by simp, norm_cpow_eq_rpow_re_of_pos hx0, hre,
        Real.sqrt_eq_rpow]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    have hρp : 0 < ‖(ρ : ℂ)‖ ^ 2 := by have := norm_pos_iff.2 hρ0; positivity
    rw [mul_div_assoc', div_le_iff₀ hρp]
    calc (analyticOrderNatAt Λf ρ : ℝ) * ‖(x : ℂ) ^ (ρ : ℂ) - 1‖
        ≤ (analyticOrderNatAt Λf ρ : ℝ) * (√(x : ℝ) + 1) := by gcongr
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hρp.ne']; ring
  have hSzb : ‖Sz‖ ≤ (√(x : ℝ) + 1) * LLS.Z2 χ := by
    have hs : Summable fun ρ : {ρ : ℂ // Λf ρ = 0} => ‖(analyticOrderNatAt Λf ρ : ℂ)
        * (((x : ℂ) ^ (ρ : ℂ) - 1) / (ρ : ℂ) ^ 2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsq.mul_left _)
    calc ‖Sz‖ ≤ _ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' ρ : {ρ : ℂ // Λf ρ = 0}, (√(x : ℝ) + 1)
            * ((analyticOrderNatAt Λf ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) :=
          hs.tsum_le_tsum hterm (hsq.mul_left _)
      _ = (√(x : ℝ) + 1) * LLS.Z2 χ := by rw [tsum_mul_left]; rfl
  have hχi : χ⁻¹ ≠ 1 := by simpa using hχ
  have hs1 : DirichletCharacter.completedLFunction χ⁻¹ 1 ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi) (by simp)
  have hFE := ZeroSumAux.logDeriv_functional_equation hprim hχ hs1
  rw [sub_self] at hFE
  have hD0 : -(LLS.D χ 0) = (Real.log N : ℂ) + LLS.D χ⁻¹ 1 := hFE
  have hG := norm_logGamma_le χ x hx (Real.log N) (Real.log_natCast_nonneg N) hl4
  have hsplit : LLS.logSum χ x = -Sz
      + (((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ⁻¹ 1) * (Real.log x : ℂ)
      + (((1 / 2 * Real.log N * Real.log x : ℝ) : ℂ)
        + (LogAux.lgammaPart χ x + gammaLogDeriv χ 2 * (Real.log x : ℂ))) := by
    rw [he]
    have : -(LLS.D χ 0) * (Real.log x : ℂ) = ((Real.log N : ℂ) + LLS.D χ⁻¹ 1) * (Real.log x : ℂ) := by
      rw [hD0]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination this
  rw [hsplit]
  have hl0 : 0 ≤ Real.log x := by linarith
  calc _ ≤ ‖-Sz‖ + ‖(((1 / 2 * Real.log N : ℝ) : ℂ) + LLS.D χ⁻¹ 1) * (Real.log x : ℂ)‖
        + ‖((1 / 2 * Real.log N * Real.log x : ℝ) : ℂ)
          + (LogAux.lgammaPart χ x + gammaLogDeriv χ 2 * (Real.log x : ℂ))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
        have : ((1 / 2 * Real.log N * Real.log x : ℝ) : ℂ)
            = ((1 / 2 * Real.log N * Real.log x : ℝ) : ℂ) := rfl
        linarith

end LLS.Thm14

end

section


/-!
# `−ζ'/ζ(s) − 1/(s − 1) → −γ` as `s → 1⁺`

With `ζ(s) = (s − 1)⁻¹ ζ₁(s)` (Mathlib's entire `riemannZeta₁`, `ζ₁(1) = 1`, `ζ₁'(1) = γ`),
`−ζ'/ζ = (s − 1)⁻¹ − ζ₁'/ζ₁`, and `ζ₁'/ζ₁` is continuous at `1`. For real `s > 1`,
`Σ Λ(n) n^{−s} = −ζ'(s)/ζ(s)`.
-/

namespace LLS.Sharp.Principal

open Filter Topology Real ArithmeticFunction

/-- `Σ_n Λ(n) n^{−s}` for real `s`. -/
noncomputable def Lr (s : ℝ) : ℝ := ∑' n : ℕ, (Λ n : ℝ) * (n : ℝ) ^ (-s)

lemma term_eq_ofReal {s : ℝ} (n : ℕ) :
    LSeries.term (fun n => (Λ n : ℂ)) (s : ℂ) n = (((Λ n : ℝ) * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hn0, Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.cpow_neg, div_eq_mul_inv]

lemma summable_Lr {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ => (Λ n : ℝ) * (n : ℝ) ^ (-s) := by
  have h := LSeriesSummable_vonMangoldt (s := (s : ℂ)) (by simpa using hs)
  have h2 : Summable fun n : ℕ => (((Λ n : ℝ) * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
    refine h.congr fun n => ?_
    exact term_eq_ofReal n
  exact Complex.summable_ofReal.mp h2

lemma Lr_eq {s : ℝ} (hs : 1 < s) :
    (Lr s : ℂ) = -deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ) := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hs),
    LSeries, Lr, Complex.ofReal_tsum]
  exact tsum_congr fun n => (term_eq_ofReal n).symm

lemma neg_logDeriv_zeta_eq {s : ℂ} (hs : s ≠ 1) (h1 : riemannZeta₁ s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹
      = -(deriv riemannZeta₁ s / riemannZeta₁ s) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs, riemannZeta_eq_inv_sub_mul hs]
  field_simp
  ring

theorem tendsto_neg_logDeriv_zeta :
    Tendsto (fun s : ℂ => -deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹) (𝓝[≠] 1)
      (𝓝 (-Real.eulerMascheroniConstant : ℂ)) := by
  have hc : ContinuousAt (fun s => -(deriv riemannZeta₁ s / riemannZeta₁ s)) 1 :=
    (differentiable_riemannZeta₁.deriv.continuous.continuousAt.div
      differentiable_riemannZeta₁.continuous.continuousAt (by simp)).neg
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  simp only [deriv_riemannZeta₁_one, riemannZeta₁_one, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds riemannZeta₁_ne_zero_of_near_one] with s hs h1
  exact (neg_logDeriv_zeta_eq hs h1).symm

/-- `Σ Λ(n) n^{−s} − 1/(s − 1) → −γ` as `s → 1⁺`. -/
theorem tendsto_Lr_sub :
    Tendsto (fun s : ℝ => Lr s - 1 / (s - 1)) (𝓝[>] 1) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := Complex.continuous_ofReal.tendsto (1:ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : (1:ℝ) < s := hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact_mod_cast hs.ne'
  have h2 := (Complex.continuous_re.tendsto _).comp (tendsto_neg_logDeriv_zeta.comp h1)
  simp only [Complex.neg_re, Complex.ofReal_re] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : (1:ℝ) < s := hs
  simp only [Function.comp_apply]
  rw [← Lr_eq hs]
  have : ((s : ℂ) - 1)⁻¹ = ((1 / (s - 1) : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_sub, Complex.ofReal_re]

end LLS.Sharp.Principal

end

section



/-!
# The tail `∫_x^∞ (t − θ(t)) w(t) dt` for `x ≥ e^{30}`

`t − θ = (t − ψ) + (ψ − θ)`. The first part is integrated by parts against `E = Ψ₁ − t²/2`
(`|E(t)| ≤ t^{3/2}/20 + 4t`, right derivative `ψ(t) − t`), giving `≤ 0.32/(√x log x)`. The second
uses `ψ − θ ≤ ψ(√t) + ψ(t^{1/3}) + ψ(t^{1/5})` and `ψ(s) ≤ s + s^{3/4}`; its main part is
`∫_x^∞ √t w(t) dt ≤ (31/30)·2/(√x log x)`.
-/

namespace Robin

open Filter Topology Real Chebyshev MeasureTheory Set





/-- `E(t) = Ψ₁(t) − t²/2`. -/
noncomputable def E1 (t : ℝ) : ℝ := psi1 t - t ^ 2 / 2

lemma E1_hasDerivWithinAt (t : ℝ) : HasDerivWithinAt E1 (ψ t - t) (Ioi t) t := by
  have h2 : HasDerivWithinAt (fun u : ℝ => u ^ 2 / 2) t (Ioi t) t := by
    have := ((hasDerivAt_pow 2 t).div_const 2).hasDerivWithinAt (s := Ioi t)
    convert this using 1; push_cast; ring
  exact (psi1_hasDerivWithinAt t).sub h2

lemma E1_continuous : Continuous E1 := by
  unfold E1; exact psi1_continuous.sub (by fun_prop)




/-- `A(t) = t^{-1/2}/20 + 4 t^{-1}`, so that `|E(t)| ≤ t² A(t)`. -/
noncomputable def Abd (t : ℝ) : ℝ := t ^ (-(1 : ℝ) / 2) / 20 + 4 * t ^ (-(1 : ℝ))



lemma E1_le_Abd (hB : Psi1NatBound) {t : ℝ} (ht : 16 ≤ t) : |E1 t| ≤ t ^ 2 * Abd t := by
  have ht0 : 0 < t := by linarith
  have h := psi1_bound hB ht
  have e1 : t ^ ((3 : ℝ) / 2) = t ^ 2 * t ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num
  have e2 : 4 * t = t ^ 2 * (4 * t ^ (-(1 : ℝ))) := by
    rw [Real.rpow_neg_one]; field_simp
  unfold E1 Abd
  calc |psi1 t - t ^ 2 / 2| ≤ t ^ ((3 : ℝ) / 2) / 20 + 4 * t := h
    _ = t ^ 2 * (t ^ (-(1 : ℝ) / 2) / 20 + 4 * t ^ (-(1 : ℝ))) := by
      rw [e1, e2]; ring















end Robin

end

section



/-!
# `∫₁^∞ (Ψ₁(t) − t²/2) t^{−3} dt = −γ/2 − 3/4`

For real `s > 1`, `∫₁^∞ Ψ₁(t) t^{−s−2} dt = Σ Λ(n) n^{−s}/(s(s+1))` (Tonelli, termwise:
`∫_n^∞ (t − n) t^{−s−2} dt = n^{−s}/(s(s+1))`), so
`∫₁^∞ E(t) t^{−s−2} dt = L(s)/(s(s+1)) − 1/(2(s−1))` with `E = Ψ₁ − t²/2`, `L = −ζ'/ζ`.
Let `s → 1⁺`: the left side tends to `∫₁^∞ E(t) t^{−3}` by dominated convergence, and the right
side to `−γ/2 − 3/4` by `L(s) − 1/(s−1) → −γ`.
-/

namespace LLS.Sharp.Principal

open Filter Topology Real MeasureTheory Set ArithmeticFunction Robin Chebyshev

lemma rpow_add_one' {c : ℝ} (hc : 0 < c) (a : ℝ) : c ^ (a + 1) = c ^ a * c :=
  Real.rpow_add_one hc.ne' a

/-- `∫_{Ioi c} t^a = c^{a+1}/(−(a+1))` for `a < −1`. -/
lemma integral_Ioi_rpow' {c a : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫ t in Ioi c, t ^ a = c ^ (a + 1) / (-(a + 1)) := by
  rw [integral_Ioi_rpow_of_lt ha hc, div_neg, neg_div]

lemma integrableOn_Ioi_rpow' {c a : ℝ} (ha : a < -1) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ a) (Ioi c) :=
  integrableOn_Ioi_rpow_of_lt ha hc

/-- The term `(t − n) t^{−s−2}` as a difference of powers. -/
lemma sub_mul_rpow_eq {s n t : ℝ} (ht : 0 < t) :
    (t - n) * t ^ (-s - 2) = t ^ (-s - 1) - n * t ^ (-s - 2) := by
  have : t ^ (-s - 1) = t ^ (-s - 2) * t := by
    rw [← rpow_add_one' ht]; ring_nf
  rw [this]; ring

lemma integrableOn_sub_mul_rpow {s n c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (t - n) * t ^ (-s - 2)) (Ioi c) := by
  refine ((integrableOn_Ioi_rpow' (a := -s - 1) (by linarith) hc).sub
    ((integrableOn_Ioi_rpow' (a := -s - 2) (by linarith) hc).const_mul n)).congr_fun
    (fun t ht => (sub_mul_rpow_eq (lt_trans hc ht)).symm) measurableSet_Ioi

lemma integral_sub_mul_rpow {s n : ℝ} (hs : 0 < s) (hn : 0 < n) :
    ∫ t in Ioi n, (t - n) * t ^ (-s - 2) = n ^ (-s) / (s * (s + 1)) := by
  have e : ∫ t in Ioi n, (t - n) * t ^ (-s - 2)
      = ∫ t in Ioi n, (t ^ (-s - 1) - n * t ^ (-s - 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => sub_mul_rpow_eq (lt_trans hn ht)
  rw [e, integral_sub (integrableOn_Ioi_rpow' (by linarith) hn)
    ((integrableOn_Ioi_rpow' (by linarith) hn).const_mul n), integral_const_mul,
    integral_Ioi_rpow' (by linarith) hn, integral_Ioi_rpow' (by linarith) hn]
  have h1 : -s - 1 + 1 = -s := by ring
  have h2 : n ^ (-s - 2 + 1) = n ^ (-s) / n := by
    rw [show -s - 2 + 1 = -s - 1 by ring]
    have : n ^ (-s) = n ^ (-s - 1) * n := by rw [← rpow_add_one' hn]; ring_nf
    rw [this]; field_simp
  rw [show -(-s - 1 + 1) = s by ring, show -(-s - 2 + 1) = s + 1 by ring, h1, h2]
  have hs1 : s + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The `n`-th term of the series for `Ψ₁(t) t^{−s−2}`. -/
noncomputable def mT (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Λ n : ℝ) * (Ici (n : ℝ)).indicator (fun t => (t - n) * t ^ (-s - 2)) t

lemma psi1_mul_rpow_eq_tsum (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    psi1 t * t ^ (-s - 2) = ∑' n, mT s n t := by
  rw [tsum_eq_sum (s := Finset.range (⌊t⌋₊ + 1))]
  · rw [psi1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    simp [mT, indicator_of_mem (show t ∈ Ici (n : ℝ) from this), mul_assoc]
  · intro n hn
    have : ⌊t⌋₊ < n := by simpa [Nat.lt_succ_iff] using hn
    have : t < n := Nat.lt_of_floor_lt this
    simp [mT, indicator_of_notMem (show t ∉ Ici (n : ℝ) by simpa using this)]

lemma mT_nonneg (s : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ mT s n t := by
  unfold mT
  apply mul_nonneg vonMangoldt_nonneg
  by_cases h : t ∈ Ici (n : ℝ)
  · rw [indicator_of_mem h]
    have h' : (n : ℝ) ≤ t := h
    have : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg n) h'
    exact mul_nonneg (by linarith) (by positivity)
  · rw [indicator_of_notMem h]

lemma integrable_mT {s : ℝ} (hs : 0 < s) (n : ℕ) : IntegrableOn (mT s n) (Ioi 1) :=
  ((integrableOn_sub_mul_rpow (n := (n : ℝ)) hs one_pos).indicator measurableSet_Ici).const_mul _

lemma integral_mT {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∫ t in Ioi 1, mT s n t = (Λ n : ℝ) * (n : ℝ) ^ (-s) / (s * (s + 1)) := by
  unfold mT
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ici]
  by_cases h0 : (Λ n : ℝ) = 0
  · simp [h0]
  have hpp : IsPrimePow n := by
    by_contra h; exact h0 (by simp [vonMangoldt_apply, h])
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hpp.two_le
  have hsub : Ioi (1 : ℝ) ∩ Ici (n : ℝ) = Ici (n : ℝ) :=
    inter_eq_right.mpr (fun x hx => lt_of_lt_of_le (show (1:ℝ) < n by linarith) (mem_Ici.mp hx))
  rw [hsub, integral_Ici_eq_integral_Ioi, integral_sub_mul_rpow hs (by linarith), mul_div_assoc]

/-- **Mellin transform of `Ψ₁`.** -/
theorem mellin_psi1 {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t => psi1 t * t ^ (-s - 2)) (Ioi 1) ∧
    ∫ t in Ioi 1, psi1 t * t ^ (-s - 2) = Lr s / (s * (s + 1)) := by
  have hs0 : 0 < s := by linarith
  have hnorm : ∀ n, ∫ t in Ioi 1, ‖mT s n t‖ = (Λ n : ℝ) * (n : ℝ) ^ (-s) / (s * (s + 1)) := by
    intro n
    rw [← integral_mT hs0 n]
    exact integral_congr_ae (Eventually.of_forall fun t => Real.norm_of_nonneg (mT_nonneg s n t))
  have hsum : Summable fun n => ∫ t in Ioi 1, ‖mT s n t‖ := by
    simp_rw [hnorm]
    exact (summable_Lr hs).div_const _
  have hHas := hasSum_integral_of_summable_integral_norm (integrable_mT hs0) hsum
  have heq : ∫ t in Ioi 1, psi1 t * t ^ (-s - 2) = ∫ t in Ioi 1, ∑' n, mT s n t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      psi1_mul_rpow_eq_tsum s (le_of_lt (lt_trans zero_lt_one ht))
  have hval : ∫ t in Ioi 1, ∑' n, mT s n t = Lr s / (s * (s + 1)) := by
    rw [← hHas.tsum_eq]
    simp_rw [integral_mT hs0]
    rw [tsum_div_const, Lr]
  have hpos : 0 < Lr s := by
    refine (summable_Lr hs).tsum_pos
      (fun n => mul_nonneg vonMangoldt_nonneg (by positivity)) 2 ?_
    have : 0 < (Λ 2 : ℝ) := by
      rw [vonMangoldt_apply_prime Nat.prime_two]; exact Real.log_pos (by norm_num)
    positivity
  refine ⟨?_, by rw [heq, hval]⟩
  have hint : IntegrableOn (fun t => ∑' n, mT s n t) (Ioi 1) := by
    apply Integrable.of_integral_ne_zero
    rw [hval]; positivity
  refine hint.congr_fun (fun t ht => ?_) measurableSet_Ioi
  exact (psi1_mul_rpow_eq_tsum s (le_of_lt (lt_trans zero_lt_one ht))).symm

lemma sq_mul_rpow {t s : ℝ} (ht : 0 < t) : t ^ 2 * t ^ (-s - 2) = t ^ (-s) := by
  rw [← rpow_natCast, ← rpow_add ht]; norm_num

/-- **Mellin transform of `E = Ψ₁ − t²/2`.** -/
theorem mellin_E1 {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t => E1 t * t ^ (-s - 2)) (Ioi 1) ∧
    ∫ t in Ioi 1, E1 t * t ^ (-s - 2) = Lr s / (s * (s + 1)) - 1 / (2 * (s - 1)) := by
  obtain ⟨h1, h2⟩ := mellin_psi1 hs
  have h3 : IntegrableOn (fun t : ℝ => t ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have e : ∀ t ∈ Ioi (1 : ℝ), E1 t * t ^ (-s - 2) = psi1 t * t ^ (-s - 2) - 1 / 2 * t ^ (-s) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [E1, sub_mul, ← sq_mul_rpow ht0]; ring
  refine ⟨(h1.sub (h3.const_mul _)).congr_fun (fun t ht => (e t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_sub h1 (h3.const_mul _),
    integral_const_mul, h2, Robin.integral_Ioi_one_rpow_neg hs]
  have : s - 1 ≠ 0 := by linarith
  field_simp

/-- The bound function `q(u) = u^{−3/2}/20 + 4u^{−2}`. -/
noncomputable def qB (u : ℝ) : ℝ := u ^ (-(3 : ℝ) / 2) / 20 + 4 * u ^ (-(2 : ℝ))

lemma integrableOn_qB {x : ℝ} (hx : 0 < x) : IntegrableOn qB (Ioi x) :=
  ((integrableOn_Ioi_rpow' (by norm_num) hx).div_const _).add
    ((integrableOn_Ioi_rpow' (by norm_num) hx).const_mul _)

lemma integral_qB {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi x, qB u = x ^ (-(1 : ℝ) / 2) / 10 + 4 * x ^ (-(1 : ℝ)) := by
  unfold qB
  rw [integral_add ((integrableOn_Ioi_rpow' (by norm_num) hx).div_const _)
    ((integrableOn_Ioi_rpow' (by norm_num) hx).const_mul _), integral_div, integral_const_mul,
    integral_Ioi_rpow' (by norm_num) hx, integral_Ioi_rpow' (by norm_num) hx]
  norm_num
  ring


/-- `|E(u)| u^{−3} ≤ q(u)` for `u ≥ 16`. -/
lemma abs_E1_mul_le (hB : Psi1NatBound) {u : ℝ} (hu : 16 ≤ u) :
    |E1 u| * u ^ (-(3 : ℝ)) ≤ qB u := by
  have hu0 : 0 < u := by linarith
  have h := E1_le_Abd hB hu
  have hr : 0 ≤ u ^ (-(3 : ℝ)) := by positivity
  have e1 : u ^ 2 * u ^ (-(1 : ℝ) / 2) * u ^ (-(3 : ℝ)) = u ^ (-(3 : ℝ) / 2) := by
    rw [← rpow_natCast, ← rpow_add hu0, ← rpow_add hu0]; norm_num
  have e2 : u ^ 2 * u ^ (-(1 : ℝ)) * u ^ (-(3 : ℝ)) = u ^ (-(2 : ℝ)) := by
    rw [← rpow_natCast, ← rpow_add hu0, ← rpow_add hu0]; norm_num
  calc |E1 u| * u ^ (-(3 : ℝ)) ≤ u ^ 2 * Abd u * u ^ (-(3 : ℝ)) :=
        mul_le_mul_of_nonneg_right h hr
    _ = qB u := by
        unfold Abd qB
        rw [← e1, ← e2]; ring

lemma continuousOn_rpow_const_pos (a : ℝ) : ContinuousOn (fun t : ℝ => t ^ a) (Ioi 0) :=
  fun t ht => (Real.continuousAt_rpow_const t a (Or.inl (ne_of_gt ht))).continuousWithinAt

lemma integrableOn_abs_E1_mul (hB : Psi1NatBound) :
    IntegrableOn (fun t => |E1 t| * t ^ (-(3 : ℝ))) (Ioi 1) := by
  have hc : ContinuousOn (fun t => |E1 t| * t ^ (-(3 : ℝ))) (Ioi 0) :=
    (E1_continuous.abs.continuousOn).mul (continuousOn_rpow_const_pos _)
  have hsplit : Ioi (1 : ℝ) = Ioc 1 16 ∪ Ioi 16 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact ((hc.mono fun t (ht : t ∈ Icc (1:ℝ) 16) => show (0:ℝ) < t from
      lt_of_lt_of_le one_pos ht.1).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  · refine (integrableOn_qB (by norm_num : (0:ℝ) < 16)).mono' ?_ ?_
    · exact (hc.mono fun t (ht : t ∈ Ioi (16:ℝ)) => show (0:ℝ) < t by
        have : (16:ℝ) < t := ht; linarith).aestronglyMeasurable
        measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 16 < t) => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact abs_E1_mul_le hB ht.le

/-- **The constant.** `∫₁^∞ E(t) t^{−3} dt = −γ/2 − 3/4`. -/
theorem integral_E1_mul_rpow (hB : Psi1NatBound) :
    ∫ t in Ioi 1, E1 t * t ^ (-(3 : ℝ)) = -Real.eulerMascheroniConstant / 2 - 3 / 4 := by
  have hdom := integrableOn_abs_E1_mul hB
  have hL : Tendsto (fun s : ℝ => ∫ t in Ioi 1, E1 t * t ^ (-s - 2)) (𝓝[>] 1)
      (𝓝 (∫ t in Ioi 1, E1 t * t ^ (-(3 : ℝ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => |E1 t| * t ^ (-(3 : ℝ)))
      ?_ ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (mellin_E1 hs).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
      have ht0 : 0 < t := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le ht.le (by linarith)) (abs_nonneg _)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) => ?_
      have ht0 : t ≠ 0 := by linarith
      have hc : ContinuousAt (fun s : ℝ => E1 t * t ^ (-s - 2)) 1 :=
        continuousAt_const.mul ((Real.continuousAt_const_rpow ht0).comp
          ((continuousAt_id.neg).sub continuousAt_const))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
      convert this using 2
      norm_num
  have hR : Tendsto (fun s : ℝ => Lr s / (s * (s + 1)) - 1 / (2 * (s - 1))) (𝓝[>] 1)
      (𝓝 (-Real.eulerMascheroniConstant / 2 - 3 / 4)) := by
    have hp : Tendsto (fun s : ℝ => s * (s + 1)) (𝓝[>] 1) (𝓝 (1 * (1 + 1))) :=
      ((continuous_id.mul (continuous_id.add continuous_const)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    have hq : Tendsto (fun s : ℝ => (s + 2) / (2 * s * (s + 1))) (𝓝[>] 1)
        (𝓝 ((1 + 2) / (2 * 1 * (1 + 1)))) :=
      (((continuous_id.add continuous_const).tendsto 1).div
        (((continuous_const.mul continuous_id).mul (continuous_id.add continuous_const)).tendsto 1)
        (by norm_num : (2:ℝ) * 1 * (1 + 1) ≠ 0)).mono_left nhdsWithin_le_nhds
    have h := (tendsto_Lr_sub.div hp (by norm_num : (1:ℝ) * (1 + 1) ≠ 0)).sub hq
    convert h.congr' ?_ using 2
    · norm_num
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have h1 : s - 1 ≠ 0 := by linarith
    have h2 : s ≠ 0 := by linarith
    have h3 : s + 1 ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp
    ring
  exact tendsto_nhds_unique hL (hR.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact (mellin_E1 hs).2.symm))

end LLS.Sharp.Principal

end

section


/-!
# Integral representations of the principal sums

For a weight `g` decreasing on `(a, ∞)`, `H_g(t) = Σ_{n ≤ t} Λ(n) g(n) − ψ(t) g(t)` is continuous
(it is `Σ_n Λ(n) max(g(n) − g(t), 0)`) with right derivative `−ψ(t) g'(t)`. Comparing right
derivatives:

* `g = 1/u`: `H(t) − log t − E(t)/t² + 2∫_t^∞ E u^{−3} du` is constant on `[1, ∞)`, equal to
  `1/2 + 2∫_1^∞ E u^{−3} = −1 − γ` at `t = 1`;
* `g = 1/(u log u)`: `H(t) + 1/log t − log log t − E(t) w(t) − ∫_t^∞ E w'` is constant on
  `[100, ∞)`.
-/

namespace LLS.Sharp.Principal

open Filter Topology Real MeasureTheory Set ArithmeticFunction Robin Chebyshev

/-- `H_g(t) = Σ_{n ≤ t} Λ(n) g(n) − ψ(t) g(t)`. -/
noncomputable def Hg (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (Λ n : ℝ) * g n - ψ t * g t

lemma Hg_eq_sum {g : ℝ → ℝ} (t : ℝ) :
    Hg g t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (Λ n : ℝ) * (g n - g t) := by
  rw [Hg, psi_eq_sum_range, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

lemma Hg_eq_sum_max {g : ℝ → ℝ} {a : ℝ} (ha : a < 2)
    (hg : ∀ u v, a < u → u ≤ v → g v ≤ g u) (hg' : ∀ u v, a < u → u < v → g v < g u)
    {t : ℝ} (ht : a < t) (ht0 : 0 ≤ t) {N : ℕ} (hN : ⌊t⌋₊ ≤ N) :
    Hg g t = ∑ n ∈ Finset.range (N + 1), (Λ n : ℝ) * max (g n - g t) 0 := by
  rw [Hg_eq_sum]
  refine sum_range_floor_eq t hN _ _ (by simp) (fun n _ hn => ?_) (fun n hn => ?_)
  · by_cases h0 : (Λ n : ℝ) = 0
    · simp [h0]
    have hpp : IsPrimePow n := by by_contra h; exact h0 (by simp [vonMangoldt_apply, h])
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hpp.two_le
    rw [max_eq_left (sub_nonneg.mpr (hg n t (by linarith) hn))]
  · by_cases h0 : (Λ n : ℝ) = 0
    · simp [h0]
    rw [max_eq_right (by linarith [hg' t n ht hn]), mul_zero]

lemma Hg_continuousAt {g : ℝ → ℝ} {a : ℝ} (ha : a < 2)
    (hg : ∀ u v, a < u → u ≤ v → g v ≤ g u) (hg' : ∀ u v, a < u → u < v → g v < g u)
    {t : ℝ} (ht : a < t) (ht0 : 0 < t) (hc : ContinuousAt g t) : ContinuousAt (Hg g) t := by
  set N := ⌊t⌋₊ + 1
  have hF : ContinuousAt (fun s : ℝ =>
      ∑ n ∈ Finset.range (N + 1), (Λ n : ℝ) * max (g n - g s) 0) t := by
    have : ∀ n ∈ Finset.range (N + 1), ContinuousAt
        (fun s : ℝ => (Λ n : ℝ) * max (g n - g s) 0) t := fun n _ =>
      continuousAt_const.mul ((continuousAt_const.sub hc).max continuousAt_const)
    exact tendsto_finsetSum _ this
  refine hF.congr ?_
  have htN : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t
  filter_upwards [Iio_mem_nhds htN, Ioi_mem_nhds (show max a 0 < t from max_lt ht ht0)]
    with s hs hs1
  have hs1' := max_lt_iff.mp (show max a 0 < s from hs1)
  exact (Hg_eq_sum_max ha hg hg' hs1'.1 hs1'.2.le
    (Nat.le_of_lt ((Nat.floor_lt' (by omega)).mpr hs))).symm

lemma Hg_hasDerivWithinAt {g : ℝ → ℝ} {g' t : ℝ} (ht0 : 0 ≤ t) (hd : HasDerivAt g g' t) :
    HasDerivWithinAt (Hg g) (-ψ t * g') (Ioi t) t := by
  set m := ⌊t⌋₊ with hm
  set S := ∑ n ∈ Finset.range (m + 1), (Λ n : ℝ) * g n
  have hG : HasDerivAt (fun s => S - ψ t * g s) (-ψ t * g') t := by
    simpa using (hd.const_mul (ψ t)).const_sub S
  have htm : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have heq : ∀ s, t ≤ s → s < (m : ℝ) + 1 → Hg g s = S - ψ t * g s := by
    intro s hts hs
    have hfl : ⌊s⌋₊ = m := le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr (by push_cast; exact hs)))
      (Nat.floor_le_floor hts)
    have hψ : ψ s = ψ t := by rw [psi_eq_sum_range, psi_eq_sum_range, hfl]
    simp only [Hg, hfl, hψ, S]
  refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq t le_rfl htm)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htm)] with s hs1 hs2
  exact heq s (le_of_lt hs1) hs2

/-! ### Tails `∫_t^∞ f` -/

lemma integrableOn_Ioi_of_cont {f : ℝ → ℝ} {b a : ℝ} (hf : ContinuousOn f (Ioi b))
    (hI : IntegrableOn f (Ioi a)) {s : ℝ} (hs : b < s) : IntegrableOn f (Ioi s) := by
  rcases le_or_gt a s with h | h
  · exact hI.mono_set (Ioi_subset_Ioi h)
  · rw [← Ioc_union_Ioi_eq_Ioi h.le]
    refine IntegrableOn.union ?_ hI
    exact ((hf.mono fun u (hu : u ∈ Icc s a) => show b < u from
      lt_of_lt_of_le hs hu.1).integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma tail_hasDerivAt {f : ℝ → ℝ} {b : ℝ} (hf : ContinuousOn f (Ioi b))
    (hI : ∀ s, b < s → IntegrableOn f (Ioi s)) {t : ℝ} (ht : b < t) :
    HasDerivAt (fun s => ∫ u in Ioi s, f u) (-f t) t := by
  have hd : HasDerivAt (fun s => ∫ u in t..s, f u) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl)
      (hf.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hf.continuousAt (Ioi_mem_nhds ht))
  have hG : HasDerivAt (fun s => (∫ u in Ioi t, f u) - ∫ u in t..s, f u) (-f t) t := by
    simpa using hd.const_sub (∫ u in Ioi t, f u)
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hI t ht) (hI s hs)]
  ring

/-- A function continuous on `[a, ∞)` with zero right derivative there is constant. -/
lemma const_of_right_deriv {F : ℝ → ℝ} {a : ℝ} (hc : ∀ x, a ≤ x → ContinuousAt F x)
    (hd : ∀ x, a ≤ x → HasDerivWithinAt F 0 (Ioi x) x) {x : ℝ} (hx : a ≤ x) : F x = F a :=
  constant_of_has_deriv_right_zero (fun y hy => (hc y hy.1).continuousWithinAt)
    (fun y hy => (hd y hy.1).Ici_of_Ioi) x ⟨hx, le_rfl⟩

/-! ### `P₂`: the weight `1/u` -/

/-- `f_P(u) = E(u) u^{−3}`. -/
noncomputable def fP (u : ℝ) : ℝ := E1 u * u ^ (-(3 : ℝ))

lemma rpow_neg_three {u : ℝ} (hu : 0 < u) : u ^ (-(3 : ℝ)) = (u ^ 3)⁻¹ := by
  rw [rpow_neg hu.le]; norm_cast

lemma continuousOn_fP : ContinuousOn fP (Ioi 0) :=
  E1_continuous.continuousOn.mul (continuousOn_rpow_const_pos _)

lemma integrableOn_fP (hB : Psi1NatBound) {s : ℝ} (hs : 0 < s) : IntegrableOn fP (Ioi s) := by
  refine integrableOn_Ioi_of_cont (a := 1) continuousOn_fP ?_ hs
  refine (integrableOn_abs_E1_mul hB).mono' ?_ ?_
  · exact (continuousOn_fP.mono fun u (hu : u ∈ Ioi (1:ℝ)) => show (0:ℝ) < u from
      lt_trans one_pos hu).aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) => ?_
    rw [fP, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]

/-- `D_P(t) = H_{1/u}(t) − log t − E(t)/t² + 2 ∫_t^∞ f_P`. -/
noncomputable def DP (t : ℝ) : ℝ :=
  Hg (fun u => u⁻¹) t - Real.log t - E1 t / t ^ 2 + 2 * ∫ u in Ioi t, fP u

lemma inv_anti (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : v⁻¹ ≤ u⁻¹ :=
  inv_anti₀ hu huv

lemma inv_strictAnti (u v : ℝ) (hu : 0 < u) (huv : u < v) : v⁻¹ < u⁻¹ :=
  inv_strictAnti₀ hu huv

lemma DP_continuousAt (hB : Psi1NatBound) {t : ℝ} (ht : 0 < t) : ContinuousAt DP t := by
  have h1 : ContinuousAt (Hg fun u => u⁻¹) t :=
    Hg_continuousAt (a := 0) (by norm_num) inv_anti inv_strictAnti ht ht
      (continuousAt_inv₀ ht.ne')
  have h2 : ContinuousAt (fun s => ∫ u in Ioi s, fP u) t :=
    (tail_hasDerivAt continuousOn_fP (fun s hs => integrableOn_fP hB hs) ht).continuousAt
  unfold DP
  exact ((h1.sub (continuousAt_log ht.ne')).sub
    (E1_continuous.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht.ne'))).add
    (continuousAt_const.mul h2)

lemma DP_deriv (hB : Psi1NatBound) {t : ℝ} (ht : 0 < t) : HasDerivWithinAt DP 0 (Ioi t) t := by
  have h1 := Hg_hasDerivWithinAt ht.le (hasDerivAt_inv ht.ne')
  have h2 := (Real.hasDerivAt_log ht.ne').hasDerivWithinAt (s := Ioi t)
  have h3 := (E1_hasDerivWithinAt t).div ((hasDerivAt_pow 2 t).hasDerivWithinAt (s := Ioi t))
    (by positivity)
  have h4 := ((tail_hasDerivAt continuousOn_fP (fun s hs => integrableOn_fP hB hs) ht).const_mul
    2).hasDerivWithinAt (s := Ioi t)
  have h := ((h1.sub h2).sub h3).add h4
  unfold DP
  convert h using 1
  rw [fP, rpow_neg_three ht]
  field_simp
  ring

lemma DP_one (hB : Psi1NatBound) : DP 1 = -1 - Real.eulerMascheroniConstant := by
  have hH : Hg (fun u => u⁻¹) 1 = 0 := by
    simp [Hg, Finset.sum_range_succ, psi_eq_sum_range]
  have hE : E1 1 = -1 / 2 := by
    simp [E1, psi1, Finset.sum_range_succ]; norm_num
  have hI : ∫ u in Ioi 1, fP u = -Real.eulerMascheroniConstant / 2 - 3 / 4 :=
    integral_E1_mul_rpow hB
  rw [DP, hH, hE, hI, Real.log_one]
  ring

/-- **Representation of `P₂`.** For `t ≥ 1`,
`Σ_{n ≤ t} Λ(n)(1/n − 1/t) = log t − 1 − γ + E(t)/t² − 2∫_t^∞ E(u) u^{−3} du`. -/
theorem Hg_inv_eq (hB : Psi1NatBound) {t : ℝ} (ht : 1 ≤ t) :
    Hg (fun u => u⁻¹) t = Real.log t - 1 - Real.eulerMascheroniConstant + E1 t / t ^ 2
      - 2 * ∫ u in Ioi t, fP u := by
  have h := const_of_right_deriv (F := DP) (a := 1)
    (fun x hx => DP_continuousAt hB (by linarith)) (fun x hx => DP_deriv hB (by linarith)) ht
  rw [DP_one hB, DP] at h
  linarith

/-! ### `A`: the weight `1/(u log u)` -/














end LLS.Sharp.Principal

end

section





/-!
# The principal prime sums at full precision (LLS Lemmas 2.4 and 2.6, in the form used)

Write `E(t) = Ψ₁(t) − t²/2`, so `|E(t)| ≤ t^{3/2}/20 + 4t` for `t ≥ 16` (`Robin.psi1_bound`).

* `P2sum x = log x − 1 − γ + E(x)/x² − 2∫_x^∞ E(u) u^{−3} du` (`Principal.Hg_inv_eq`; the
  constant `−1 − γ` comes from the Mellin transform of `Ψ₁` and `−ζ'/ζ(s) − 1/(s−1) → −γ`).
  The error is at most `1/(20√x) + 4/x + 2(1/(10√x) + 4/x) = 0.25/√x + 12/x`.
* `Σ_{n≤x} Λ(n)/(n log n) = K + log log x − 1/log x + ψ(x)/(x log x) + E(x)w(x) + ∫_x^∞ E w'`
  for `x ≥ 100` (`Principal.DA_eq`), and `K ≤ γ` because the sum is at most Mertens'
  `Σ_{p ≤ x} −log(1 − 1/p) = γ + log log x + o(1)`. Combining with the first item,
  `l1Sum1 x = log log x + K − 1 + γ/log x + E(x)w(x) + ∫_x^∞ E w' − ε_P(x)/log x`, and the three
  error terms are at most `(0.0625/√x + 5/x)/log x`, `(0.2875/√x + 11.5/x)/log x` and
  `(0.25/√x + 12/x)/log x`.
-/

namespace LLS.Sharp

open Real Filter Topology MeasureTheory Set Robin Chebyshev
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt
open LLS.Sharp.Principal

lemma rpow_neg_half_eq {x : ℝ} (hx : 0 < x) : x ^ (-(1 : ℝ) / 2) = 1 / √x := by
  rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]

lemma rpow_neg_one_eq {x : ℝ} : x ^ (-(1 : ℝ)) = 1 / x := by
  rw [Real.rpow_neg_one, one_div]

/-- `|∫_x^∞ E u^{−3}| ≤ x^{−1/2}/10 + 4/x` for `x ≥ 16`. -/
lemma abs_tailP_le (hB : Psi1NatBound) {x : ℝ} (hx : 16 ≤ x) :
    |∫ u in Ioi x, fP u| ≤ x ^ (-(1 : ℝ) / 2) / 10 + 4 * x ^ (-(1 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  rw [← integral_qB hx0, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_qB hx0)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : x < u) => ?_)
  have hu0 : 0 < u := by linarith
  rw [Real.norm_eq_abs, fP, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ (-(3:ℝ)))]
  exact abs_E1_mul_le hB (by linarith)


lemma abs_E1_div_le (hB : Psi1NatBound) {x : ℝ} (hx : 16 ≤ x) : |E1 x / x ^ 2| ≤ Abd x := by
  have hx0 : 0 < x := by linarith
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < x ^ 2), div_le_iff₀ (by positivity)]
  have := E1_le_Abd hB hx
  linarith


lemma P2sum_eq_Hg (x : ℕ) (hx : 1 ≤ x) : P2sum x = Hg (fun u => u⁻¹) x := by
  rw [Hg_eq_sum, Nat.floor_natCast, Finset.sum_range_succ, sub_self, mul_zero, add_zero, P2sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  field_simp

/-- `|P₂(x) − (log x − 1 − γ)| ≤ 0.25/√x + 12/x`, `x ≥ 16`, in the form used below. -/
lemma Hg_inv_bounds (hB : Psi1NatBound) {x : ℝ} (hx : 16 ≤ x) :
    Hg (fun u => u⁻¹) x = Real.log x - 1 - eulerMascheroniConstant + E1 x / x ^ 2
      - 2 * ∫ u in Ioi x, fP u ∧
    |E1 x / x ^ 2| ≤ x ^ (-(1 : ℝ) / 2) / 20 + 4 * x ^ (-(1 : ℝ)) ∧
    |∫ u in Ioi x, fP u| ≤ x ^ (-(1 : ℝ) / 2) / 10 + 4 * x ^ (-(1 : ℝ)) :=
  ⟨Hg_inv_eq hB (by linarith), abs_E1_div_le hB hx, abs_tailP_le hB hx⟩

/-- `Σ_{n<x} Λ(n)/n (1 − n/x) ≤ log x − 1 − γ + 1/(4√x) + 12/x` (cf. LLS Lemma 2.4). -/
theorem P2sum_le_sharp (hB : Robin.Psi1NatBound) (x : ℕ) (hx : 100 ≤ x) :
    P2sum x ≤ Real.log x - 1 - eulerMascheroniConstant + 0.25 / √(x : ℝ) + 12 / x := by
  have hxR : (100 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  obtain ⟨h1, h2, h3⟩ := Hg_inv_bounds hB (x := (x : ℝ)) (by linarith)
  rw [P2sum_eq_Hg x (by omega), h1]
  rw [rpow_neg_half_eq hx0, rpow_neg_one_eq] at h2 h3
  have a1 := (abs_le.mp h2).2
  have a2 := (abs_le.mp h3).1
  have e : 0.25 / √(x : ℝ) + 12 / x = 1 / √(x : ℝ) / 20 + 4 * (1 / x)
      + 2 * (1 / √(x : ℝ) / 10 + 4 * (1 / x)) := by ring
  rw [add_assoc _ (0.25 / √(x : ℝ)), e]
  linarith







end LLS.Sharp

end

section






/-!
# The bound for one non-principal character, LLS (4.4)–(4.8) with absolute values

For `χ ≠ 1` mod `q`, `s ≥ 31622`, `X = s²`, `l = log X`, `L = log q` and
`A = (s + 1)/(1 − 1/s)²`, `LLS.Thm14.norm_logSum_char` gives

  `|S(X, χ)| ≤ Pc(L, s, l) − 2A Re S'(X, χ)`,

with `S'` the Cesàro sum of LLS Lemma 2.3 and
`Pc = A((1 − 1/X)L − 1.72 + log 2 (1 + 1/X) + log 3/X) + (l − ½ log 2)²/2 + (l − ½ log 3)²/2
  + (0.627 L + 5.93) l + ½ l max(L − 3, l + 2) + 5/4`.

The primitive character `ψ` mod `f` inducing `χ` differs from `χ` only at the prime powers of
the primes `p ∣ q`, `p ∤ f`, where `|ψ| ≤ 1` (no value of `ψ(p)` is assumed). Each such prime
costs `llp + 2A lcp` and saves `A (1 − 1/X) log p` through `log f ≤ log q − Σ log p`; the net
cost is at most the `log 2`, `log 3` terms above, and is negative for `p ≥ 5`.
-/

namespace LLS.Thm14

open Complex ArithmeticFunction Finset Erdos985 Erdos985.Analytic

/-- `A(s) = (s + 1)/(1 − 1/s)²`. -/
noncomputable def Acoef (s : ℝ) : ℝ := (s + 1) / (1 - 1 / s) ^ 2

/-- The per-character bound. -/
noncomputable def Pc (L s l : ℝ) : ℝ :=
  Acoef s * ((1 - 1 / s ^ 2) * L - 1.72 + Real.log 2 * (1 + 1 / s ^ 2) + Real.log 3 / s ^ 2)
    + (l - Real.log 2 / 2) ^ 2 / 2 + (l - Real.log 3 / 2) ^ 2 / 2
    + (0.627 * L + 5.93) * l + (1 / 2 * l * max (L - 3) (l + 2) + 5 / 4)

/-! ### Numerical facts -/

lemma logX_ge {s : ℕ} (hs : 31622 ≤ s) : 20.72 ≤ Real.log ((s ^ 2 : ℕ) : ℝ) := by
  have h := LLS.log_ge_of_pow 999950884 30614 1024 (by norm_num) (by decide +kernel)
  have h2 : Real.log ((999950884 : ℕ) : ℝ) ≤ Real.log ((s ^ 2 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by nlinarith : 999950884 ≤ s ^ 2))
  norm_num at h h2 ⊢
  linarith

lemma sq_log_le {s : ℕ} (hs : 31622 ≤ s) : Real.log ((s ^ 2 : ℕ) : ℝ) ^ 2 ≤ s := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsR : (31622 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 := Real.log_le_rpow_div hs0 (show (0 : ℝ) < 1 / 4 by norm_num)
  have e : Real.log ((s ^ 2 : ℕ) : ℝ) = 2 * Real.log s := by push_cast; rw [Real.log_pow]; norm_num
  rw [e]
  have hq : ((s : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(s : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0, Real.sqrt_eq_rpow]; norm_num
  have hsq : √(s : ℝ) * √(s : ℝ) = s := Real.mul_self_sqrt hs0
  have h64 : (64 : ℝ) ≤ √(s : ℝ) := by
    rw [show (64 : ℝ) = √4096 by rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hl0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have h2 : Real.log s ≤ 4 * (s : ℝ) ^ (1 / 4 : ℝ) := by
    have := h1; rw [div_eq_mul_inv] at this; norm_num at this ⊢; linarith
  have h3 : Real.log s ^ 2 ≤ 16 * √(s : ℝ) := by
    rw [← hq]; nlinarith
  nlinarith

lemma EUpar_le (a : ℕ) {x : ℝ} (hx : 10 ^ 8 ≤ x) : LLS.Sharp.EUpar a x ≤ -0.86 := by
  obtain ⟨g1, g2, p1, p2, l1, l2⟩ := LLS.Sharp.consts
  have hx0 : 0 < x := by linarith
  have hinv : 1 / x ≤ 1 / 10 ^ 8 := one_div_le_one_div_of_le (by norm_num) hx
  have hinv0 : 0 ≤ 1 / x := by positivity
  have hlx : Real.log x / x ≤ 1 / 1000 := by
    have hsx := Real.sqrt_nonneg x
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx0)
    rw [Real.log_sqrt hx0.le] at h1
    have hss : √x * √x = x := Real.mul_self_sqrt hx0.le
    have h31 : (10000 : ℝ) ≤ √x := by
      rw [show (10000 : ℝ) = √(10000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ hx0]
    nlinarith
  have hlx' : 1 / x * Real.log x ≤ 1 / 1000 := by rw [one_div_mul_eq_div]; exact hlx
  unfold LLS.Sharp.EUpar LLS.Sharp.G3par
  split_ifs <;> first | contradiction | nlinarith

lemma gamma100 (a : ℕ) :
    max |LLS.Sharp.ELpar a (100 : ℕ)| |LLS.Sharp.EUpar a (100 : ℕ)| ≤ 1.5 := by
  obtain ⟨g1, g2, p1, p2, l1, l2⟩ := LLS.Sharp.consts
  have h1 := LLS.log_ge_of_pow 100 6803 1024 (by norm_num) (by decide +kernel)
  have h2 := LLS.log_le_of_pow 100 6804 1024 (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h1 h2 ⊢
  unfold LLS.Sharp.ELpar LLS.Sharp.EUpar LLS.Sharp.G3par
  split_ifs <;> first | contradiction |
    (rw [max_le_iff, abs_le, abs_le]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith)

lemma P2sum100_le (hGRH : DirichletLNonvanishingRightOfHalf) : LLS.P2sum 100 ≤ 3.18 := by
  have h := LLS.Sharp.P2sum_le_sharp (LLS.psi1NatBound_of_GRH hGRH) 100 le_rfl
  obtain ⟨g1, -, -, -, -, -⟩ := LLS.Sharp.consts
  have h2 := LLS.log_le_of_pow 100 6804 1024 (by norm_num) (by norm_num) (by decide +kernel)
  have hs : √((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  push_cast at h h2
  linarith

/-! ### Comparing a character with the primitive character inducing it -/

lemma cesShift_eq_succ {M : ℕ} (φ : DirichletCharacter ℂ M) (x : ℕ) :
    LLS.cesShift φ x = ∑ n ∈ range (x + 1),
      (Λ n : ℂ) * φ n * ((1 / (n : ℝ) * (1 - (n : ℝ) / x) : ℝ) : ℂ) := by
  rw [LLS.cesShift, sum_range_succ]
  have hlast : (Λ x : ℂ) * φ x * ((1 / (x : ℝ) * (1 - (x : ℝ) / x) : ℝ) : ℂ) = 0 := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      simp [div_self this]
  rw [hlast, add_zero]
  refine sum_congr rfl fun n _ => ?_
  push_cast; ring

theorem norm_diff_le {f q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ f) (hval : ∀ n : ℕ, n.Coprime q → ψ n = χ n) (x : ℕ)
    (w : ℕ → ℝ) (hw : ∀ n ≤ x, 0 ≤ w n) :
    ‖∑ n ∈ range (x + 1), (Λ n : ℂ) * χ n * (w n : ℂ)
        - ∑ n ∈ range (x + 1), (Λ n : ℂ) * ψ n * (w n : ℂ)‖
      ≤ ∑ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ f), ∑ n ∈ ppF x p, (Λ n : ℝ) * w n := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  have hcopf : ∀ n : ℕ, ψ n ≠ 0 → n.Coprime f := fun n hn => by
    have hu : IsUnit (n : ZMod f) := by
      by_contra h
      exact hn (MulChar.map_nonunit ψ h)
    exact (ZMod.isUnit_iff_coprime n f).1 hu
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ range (x + 1), ‖(Λ n : ℂ) * χ n * (w n : ℂ) - (Λ n : ℂ) * ψ n * (w n : ℂ)‖
      ≤ if (¬ n.Coprime q ∧ ψ (n : ZMod f) ≠ 0) then (Λ n : ℝ) * w n else 0 := by
    intro n hn
    have hnx : n ≤ x := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have hlw : 0 ≤ (Λ n : ℝ) * w n := mul_nonneg vonMangoldt_nonneg (hw n hnx)
    by_cases hc : n.Coprime q
    · rw [if_neg (fun h => h.1 hc), hval n hc, sub_self, norm_zero]
    · have hχ0 : χ n = 0 := by
        have : ¬ IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).1 h)
        exact MulChar.map_nonunit χ this
      by_cases h0 : ψ n = 0
      · rw [if_neg (fun h => h.2 h0), hχ0, h0]; simp
      · rw [if_pos ⟨hc, h0⟩, hχ0]
        have e : (Λ n : ℂ) * 0 * (w n : ℂ) - (Λ n : ℂ) * ψ n * (w n : ℂ)
            = -((((Λ n : ℝ) * w n : ℝ) : ℂ) * ψ n) := by push_cast; ring
        rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlw]
        have := DirichletCharacter.norm_le_one ψ n
        nlinarith
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  refine sum_le_sum_ppF x _ _ w hw fun n _ hc hpp => ?_
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
  rw [Nat.Prime.pow_minFac hr hk.ne']
  simp only [mem_filter, Nat.mem_primeFactors]
  refine ⟨⟨hr, ?_, hq⟩, ?_⟩
  · by_contra hd
    exact hc.1 (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hr).2 hd))
  · intro hd
    have hcop := hcopf _ hc.2
    have : r.Coprime f := Nat.Coprime.coprime_dvd_left (dvd_pow_self r hk.ne') hcop
    exact (Nat.Prime.coprime_iff_not_dvd hr).1 this hd

/-! ### The cost of the primes dividing `q` but not the conductor -/

lemma prime_cost (s : ℕ) (hs : 31622 ≤ s) (p : ℕ) (hp : p.Prime) :
    llp (s ^ 2) p + 2 * Acoef s * lcp (s ^ 2) p
        - Acoef s * (1 - 1 / (s : ℝ) ^ 2) * Real.log p
      ≤ (if p = 2 then Acoef s * Real.log 2 * (1 + 1 / (s : ℝ) ^ 2)
            + (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 2 / 2) ^ 2 / 2
          else if p = 3 then Acoef s * Real.log 3 / (s : ℝ) ^ 2
            + (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 3 / 2) ^ 2 / 2
          else 0) := by
  set X := s ^ 2
  set l := Real.log ((X : ℕ) : ℝ)
  have hsR : (31622 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) < s := by linarith
  have hA : (s : ℝ) ≤ Acoef s := by
    unfold Acoef
    have h1 : 0 < 1 - 1 / (s : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact hs1
    have h2 : (1 - 1 / (s : ℝ)) ^ 2 ≤ 1 := by
      have : 1 / (s : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith [one_div_pos.2 (show (0 : ℝ) < s by linarith)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hA0 : 0 ≤ Acoef s := by linarith
  have hX : (1 : ℕ) ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hl := logX_ge hs
  have hl2 := sq_log_le hs
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hsq1 : 1 / (s : ℝ) ^ 2 ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsq0 : 0 ≤ 1 / (s : ℝ) ^ 2 := by positivity
  have hX2 : ((X : ℕ) : ℝ) = (s : ℝ) ^ 2 := by simp [X]
  have log2 := Real.log_two_gt_d9
  have hid2 : Acoef s * Real.log 2 * (1 + 1 / (s : ℝ) ^ 2)
      + Acoef s * (1 - 1 / (s : ℝ) ^ 2) * Real.log 2 = 2 * Acoef s * Real.log 2 := by ring
  have hid3 : Acoef s * Real.log 3 / (s : ℝ) ^ 2
      + Acoef s * (1 - 1 / (s : ℝ) ^ 2) * Real.log 3 = Acoef s * Real.log 3 := by
    field_simp; ring
  have log2' := Real.log_two_lt_d9
  rcases lt_or_ge X p with hpx | hpx
  · -- no prime power of `p` below `X`
    rw [llp_eq_zero hp hpx, lcp_eq_zero hp hpx]
    have hrhs : 0 ≤ (if p = 2 then Acoef s * Real.log 2 * (1 + 1 / (s : ℝ) ^ 2)
            + (l - Real.log 2 / 2) ^ 2 / 2
          else if p = 3 then Acoef s * Real.log 3 / (s : ℝ) ^ 2 + (l - Real.log 3 / 2) ^ 2 / 2
          else 0) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
      split_ifs <;> positivity
    have : 0 ≤ Acoef s * (1 - 1 / (s : ℝ) ^ 2) * Real.log p := by
      have : 0 ≤ 1 - 1 / (s : ℝ) ^ 2 := by linarith
      positivity
    linarith
  · have hl1 := llp_le X p hp hX
    have hc1 := lcp_le X p hp hX
    have hlpX : Real.log p ≤ l := Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpx)
    have hc2 : 2 * Acoef s * lcp X p ≤ 2 * Acoef s * (Real.log p / ((p : ℝ) - 1)) := by
      have := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ 2 * Acoef s by linarith); linarith
    split_ifs with h2 h3
    · subst h2
      simp only [Nat.cast_ofNat] at *
      norm_num at hc2
      linarith
    · subst h3
      simp only [Nat.cast_ofNat] at *
      norm_num at hc2
      linarith
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_contra h
        interval_cases p <;> simp_all <;> exact absurd hp (by decide)
      have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hlog5 : 1.6 ≤ Real.log p := by
        have := LLS.log_ge_of_pow 5 594 256 (by norm_num) (by decide +kernel)
        have h5 : Real.log 5 ≤ Real.log p := Real.log_le_log (by norm_num) hp5R
        push_cast at this; linarith
      have hfrac : Real.log p / ((p : ℝ) - 1) ≤ Real.log p / 4 :=
        div_le_div_of_nonneg_left hlp (by norm_num) (by linarith)
      have hsq : (l - Real.log p / 2) ^ 2 ≤ l ^ 2 := by nlinarith
      have hmul : Acoef s * (1 - 1 / (s : ℝ) ^ 2) * Real.log p
          ≥ Acoef s * (999 / 1000) * Real.log p := by
        have : 999 / 1000 ≤ 1 - 1 / (s : ℝ) ^ 2 := by linarith
        have := mul_le_mul_of_nonneg_left this hA0
        nlinarith
      have hAl : Acoef s * Real.log p ≥ (s : ℝ) * 1.6 := by nlinarith
      nlinarith

theorem bad_cost (s : ℕ) (hs : 31622 ≤ s) (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) :
    ∑ p ∈ R, (llp (s ^ 2) p + 2 * Acoef s * lcp (s ^ 2) p
        - Acoef s * (1 - 1 / (s : ℝ) ^ 2) * Real.log p)
      ≤ Acoef s * Real.log 2 * (1 + 1 / (s : ℝ) ^ 2)
            + (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 2 / 2) ^ 2 / 2
        + (Acoef s * Real.log 3 / (s : ℝ) ^ 2
            + (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 3 / 2) ^ 2 / 2) := by
  classical
  set g : ℕ → ℝ := fun p => if p = 2 then Acoef s * Real.log 2 * (1 + 1 / (s : ℝ) ^ 2)
            + (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 2 / 2) ^ 2 / 2
          else if p = 3 then Acoef s * Real.log 3 / (s : ℝ) ^ 2
            + (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 3 / 2) ^ 2 / 2
          else 0
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hA0 : 0 ≤ Acoef s := by unfold Acoef; positivity
  have hg0 : ∀ p, 0 ≤ g p := fun p => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    simp only [g]; split_ifs <;> positivity
  calc _ ≤ ∑ p ∈ R, g p := sum_le_sum fun p hp => prime_cost s hs p (hR p hp)
    _ ≤ ∑ p ∈ ({2, 3} : Finset ℕ), g p := by
        rw [← sum_filter_of_ne (p := fun p => p ∈ ({2, 3} : Finset ℕ)) (fun p _ h => by
          simp only [g] at h; split_ifs at h with h2 h3 <;> simp_all)]
        exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2)
          fun p _ _ => hg0 p
    _ = _ := by rw [sum_pair (by norm_num)]; simp [g]

/-! ### The per-character bound -/

theorem norm_logSum_char (hGRH : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℕ) (hs : 31622 ≤ s) :
    ‖LLS.logSum χ (s ^ 2)‖
      ≤ Pc (Real.log q) s (Real.log ((s ^ 2 : ℕ) : ℝ))
        - 2 * Acoef s * (LLS.cesShift χ (s ^ 2)).re := by
  classical
  set X := s ^ 2 with hXdef
  set L := Real.log q
  set f := χ.conductor with hf
  have hfq : f ∣ q := χ.conductor_dvd_level
  have hq0 : q ≠ 0 := NeZero.ne q
  have hf0 : f ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hfq))
  have : NeZero f := ⟨hf0⟩
  set ψ := χ.primitiveCharacter
  have hψprim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hψ1 : ψ ≠ 1 := fun h => hχ (by
    rw [← χ.changeLevel_primitiveCharacter]
    change DirichletCharacter.changeLevel _ ψ = 1
    rw [h, map_one])
  have hψval : ∀ n : ℕ, n.Coprime q → ψ n = χ n := fun n hn => by
    have := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
      (Nat.isCoprime_iff_coprime.2 hn)
    simpa using this
  set R := q.primeFactors.filter (fun p => ¬ p ∣ f) with hR
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  -- numerical facts
  have hsR : (31622 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX2 : 2 ≤ X := by nlinarith
  have hXR : ((X : ℕ) : ℝ) = (s : ℝ) ^ 2 := by rw [hXdef]; push_cast; ring
  have hsqX : √((X : ℕ) : ℝ) = s := by rw [hXR, Real.sqrt_sq hs0.le]
  have hl : 20.72 ≤ Real.log ((X : ℕ) : ℝ) := logX_ge hs
  have hl4 : 4 ≤ Real.log ((X : ℕ) : ℝ) := by linarith
  have hX9 : (10 : ℝ) ^ 8 ≤ (X : ℕ) := by rw [hXR]; nlinarith
  set A := Acoef s with hAdef
  have hden : 0 < (1 - 1 / (s : ℝ)) ^ 2 := by
    have : 1 / (s : ℝ) < 1 := by rw [div_lt_one hs0]; linarith
    nlinarith
  have hA0 : 0 ≤ A := by unfold A Acoef; positivity
  have hAZ : ∀ Z : ℝ, (s + 1) * Z = A * (Z * (1 - 1 / (s : ℝ)) ^ 2) := fun Z => by
    have : (s : ℝ) - 1 ≠ 0 := by linarith
    unfold A Acoef; field_simp
  -- step 1: compare with ψ
  have hdS : ‖LLS.logSum χ X - LLS.logSum ψ X‖ ≤ ∑ p ∈ R, llp X p := by
    have := norm_diff_le χ ψ hψval X (fun n => Real.log ((X : ℝ) / n)) (fun n hn => log_div_nonneg hn)
    simpa [LLS.logSum, llp, hR] using this
  have hdC : ‖LLS.cesShift χ X - LLS.cesShift ψ X‖ ≤ ∑ p ∈ R, lcp X p := by
    have := norm_diff_le χ ψ hψval X (fun n => 1 / (n : ℝ) * (1 - (n : ℝ) / X))
      (fun n hn => ces_weight_nonneg hn)
    rw [cesShift_eq_succ, cesShift_eq_succ]
    simpa [lcp, hR] using this
  have hreC : -(LLS.cesShift ψ X).re ≤ -(LLS.cesShift χ X).re + ∑ p ∈ R, lcp X p := by
    have := (Complex.abs_re_le_norm (LLS.cesShift χ X - LLS.cesShift ψ X)).trans hdC
    rw [Complex.sub_re] at this
    have := le_abs_self ((LLS.cesShift χ X).re - (LLS.cesShift ψ X).re)
    linarith
  -- step 2: the primitive character
  have hP := norm_logSum_le hGRH hψprim hψ1 X hX1 hl4
  rw [hsqX] at hP
  have hZ := (LLS.Sharp.AssemblyAux.cesShift_two_sided hGRH hψprim hψ1 X hX2).1
  rw [hsqX] at hZ
  have hG := (LLS.Sharp.AssemblyAux.gamma_shift_bounds ψ X hX1).2
  have hEU := EUpar_le (parity ψ) hX9
  have hZ' : LLS.Z2 ψ * (1 - 1 / (s : ℝ)) ^ 2
      ≤ (1 - 1 / (s : ℝ) ^ 2) * Real.log f + (-2 * (LLS.cesShift ψ X).re) + 2 * (-0.86) := by
    rw [hXR] at hZ; linarith
  have hZA : (s + 1) * LLS.Z2 ψ
      ≤ A * ((1 - 1 / (s : ℝ) ^ 2) * Real.log f) + A * (-2 * (LLS.cesShift ψ X).re)
        + A * (2 * (-0.86)) := by
    rw [hAZ, ← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left hZ' hA0
  -- step 3: `|V'|`
  have hM := maxV_le hGRH hψprim hψ1 100 (by norm_num) 1.5 (gamma100 _)
  have hP2 := P2sum100_le hGRH
  have hlf0 : 0 ≤ Real.log f := Real.log_natCast_nonneg f
  have hs100 : √((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs100] at hM
  have hV : ‖((1 / 2 * Real.log f : ℝ) : ℂ) + LLS.D ψ⁻¹ 1‖ ≤ 0.627 * Real.log f + 5.93 := by
    have hmax := le_max_right ‖((1 / 2 * Real.log f : ℝ) : ℂ) + LLS.D ψ 1‖
      ‖((1 / 2 * Real.log f : ℝ) : ℂ) + LLS.D ψ⁻¹ 1‖
    have h79 : (1 - 1 / ((100 : ℕ) : ℝ) - 2 / 10) = 0.79 := by norm_num
    have h99 : (1 - 1 / ((100 : ℕ) : ℝ)) = 0.99 := by norm_num
    rw [h79, h99] at hM
    have := mul_le_mul_of_nonneg_right hmax (show (0 : ℝ) ≤ 0.79 by norm_num)
    linarith
  -- step 4: the conductor
  have hlfq := LLS.log_add_sum_log_le hfq hq0
  rw [← hR] at hlfq
  have hRlog : 0 ≤ ∑ p ∈ R, Real.log p := sum_nonneg fun p hp =>
    Real.log_nonneg (by exact_mod_cast (hRp p hp).one_lt.le)
  have hlfL : Real.log f ≤ L := by linarith
  have hmax : max (Real.log f - 3) (Real.log ((X : ℕ) : ℝ) + 2) ≤ max (L - 3) (Real.log ((X : ℕ) : ℝ) + 2) :=
    max_le_max (by linarith) le_rfl
  have hbad := bad_cost s hs R hRp
  rw [← hXdef] at hbad
  -- assembly
  have hnorm : ‖LLS.logSum χ X‖ ≤ ‖LLS.logSum ψ X‖ + ∑ p ∈ R, llp X p := by
    have := norm_sub_norm_le (LLS.logSum χ X) (LLS.logSum ψ X); linarith
  have hsumR : ∑ p ∈ R, (llp X p + 2 * A * lcp X p - A * (1 - 1 / (s : ℝ) ^ 2) * Real.log p)
      = ∑ p ∈ R, llp X p + 2 * A * ∑ p ∈ R, lcp X p
        - A * (1 - 1 / (s : ℝ) ^ 2) * ∑ p ∈ R, Real.log p := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [hsumR] at hbad
  have hc1 : 0 ≤ 1 - 1 / (s : ℝ) ^ 2 := by
    have : 1 / (s : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
    linarith
  have hk1 : A * ((1 - 1 / (s : ℝ) ^ 2) * Real.log f)
      ≤ A * ((1 - 1 / (s : ℝ) ^ 2) * (L - ∑ p ∈ R, Real.log p)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc1) hA0
  have hk2 : A * (-2 * (LLS.cesShift ψ X).re) ≤ A * (-2 * (LLS.cesShift χ X).re
      + 2 * ∑ p ∈ R, lcp X p) := mul_le_mul_of_nonneg_left (by linarith) hA0
  have hk3 : ‖((1 / 2 * Real.log f : ℝ) : ℂ) + LLS.D ψ⁻¹ 1‖ * Real.log ((X : ℕ) : ℝ)
      ≤ (0.627 * L + 5.93) * Real.log ((X : ℕ) : ℝ) :=
    mul_le_mul (hV.trans (by linarith)) le_rfl (by linarith) (by linarith)
  have hk4 : 1 / 2 * Real.log ((X : ℕ) : ℝ) * max (Real.log f - 3) (Real.log ((X : ℕ) : ℝ) + 2)
      ≤ 1 / 2 * Real.log ((X : ℕ) : ℝ) * max (L - 3) (Real.log ((X : ℕ) : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hmax (by linarith)
  unfold Pc
  rw [← hAdef]
  linear_combination hnorm + hP + hZA + hk1 + hk2 + hk3 + hk4 + hbad

end LLS.Thm14

end

section


/-!
# Orthogonality over the characters trivial on a subgroup

For a subgroup `H` of `G = (ℤ/qℤ)ˣ`, `LLS.Thm14.Htil H` is the finite set of Dirichlet characters
mod `q` that are `1` on `H` (LLS's `H̃`). With `m = |H̃|`:

* `LLS.Thm14.card_Htil_le`: `m ≤ [G : H]` (they inject into the characters of `G/H`);
* `LLS.Thm14.sum_Htil_unit`: `Σ_{χ ∈ H̃} χ(v) = m` if `v ∈ H` and `0` otherwise;
* `LLS.Thm14.sum_Htil_coset`: `Σ_{χ ∈ H̃} χ(a⁻¹) χ(n) = m · 1[n ∈ aH]` for `n ∈ ℕ`;
* `LLS.Thm14.re_sum_Htil_ne_one_ge`: `Re Σ_{χ ∈ H̃, χ ≠ 1} χ(n) ≥ −1`.
-/

namespace LLS.Thm14

open Finset
open scoped Classical

variable {q : ℕ} [NeZero q]

/-- The characters mod `q` trivial on `H`. -/
noncomputable def Htil (H : Subgroup (ZMod q)ˣ) : Finset (DirichletCharacter ℂ q) :=
  (Set.toFinite {χ : DirichletCharacter ℂ q | ∀ u ∈ H, χ (u : ZMod q) = 1}).toFinset

lemma mem_Htil {H : Subgroup (ZMod q)ˣ} {χ : DirichletCharacter ℂ q} :
    χ ∈ Htil H ↔ ∀ u ∈ H, χ (u : ZMod q) = 1 := by
  simp [Htil]

lemma one_mem_Htil (H : Subgroup (ZMod q)ˣ) : (1 : DirichletCharacter ℂ q) ∈ Htil H :=
  mem_Htil.2 fun u _ => by simp

lemma quot_finite (H : Subgroup (ZMod q)ˣ) : Finite ((ZMod q)ˣ ⧸ H) :=
  Finite.of_surjective _ (QuotientGroup.mk'_surjective H)

lemma quot_exp (H : Subgroup (ZMod q)ˣ) : NeZero (Monoid.exponent ((ZMod q)ˣ ⧸ H) : ℂ) := by
  have := quot_finite H
  exact ⟨Nat.cast_ne_zero.2 (Monoid.ExponentExists.exponent_ne_zero
    (Monoid.ExponentExists.of_finite (G := (ZMod q)ˣ ⧸ H)))⟩

/-- The character of `G/H` attached to `χ ∈ H̃`. -/
noncomputable def toQuot (H : Subgroup (ZMod q)ˣ) (χ : Htil H) : ((ZMod q)ˣ ⧸ H) →* ℂˣ :=
  QuotientGroup.lift H (MulChar.toUnitHom (χ : DirichletCharacter ℂ q)) (by
    intro u hu
    rw [MonoidHom.mem_ker]
    ext
    simpa [MulChar.coe_toUnitHom] using mem_Htil.1 χ.2 u hu)

lemma toQuot_injective (H : Subgroup (ZMod q)ˣ) : Function.Injective (toQuot H) := by
  intro χ ψ h
  apply Subtype.ext
  apply MulChar.ext
  intro u
  have := congrArg (fun φ : ((ZMod q)ˣ ⧸ H) →* ℂˣ => (φ (QuotientGroup.mk u) : ℂ)) h
  simpa [toQuot, MulChar.coe_toUnitHom] using this

theorem card_Htil_le (H : Subgroup (ZMod q)ˣ) : (Htil H).card ≤ H.index := by
  have := quot_finite H
  have := quot_exp H
  have hfin : Finite (((ZMod q)ˣ ⧸ H) →* ℂˣ) := by
    have h := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity ((ZMod q)ˣ ⧸ H) ℂ
    exact Nat.finite_of_card_ne_zero (by rw [h]; exact Nat.card_pos.ne')
  rw [← Nat.card_eq_finsetCard]
  calc Nat.card (Htil H) ≤ Nat.card (((ZMod q)ˣ ⧸ H) →* ℂˣ) :=
        Nat.card_le_card_of_injective _ (toQuot_injective H)
    _ = Nat.card ((ZMod q)ˣ ⧸ H) :=
        CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity ((ZMod q)ˣ ⧸ H) ℂ
    _ = H.index := rfl

/-- A character trivial on `H` and not `1` at `v ∉ H`. -/
lemma exists_Htil_ne_one (H : Subgroup (ZMod q)ˣ) {v : (ZMod q)ˣ} (hv : v ∉ H) :
    ∃ χ ∈ Htil H, χ (v : ZMod q) ≠ 1 := by
  have := quot_finite H
  have := quot_exp H
  have ha : (QuotientGroup.mk v : (ZMod q)ˣ ⧸ H) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ ha
  let φ : (ZMod q)ˣ →* ℂˣ := ψ.comp (QuotientGroup.mk' H)
  refine ⟨MulChar.ofUnitHom φ, mem_Htil.2 fun u hu => ?_, fun h => hψ ?_⟩
  · rw [MulChar.ofUnitHom_coe]
    have : (QuotientGroup.mk' H u : (ZMod q)ˣ ⧸ H) = 1 := (QuotientGroup.eq_one_iff u).2 hu
    show ((ψ (QuotientGroup.mk' H u) : ℂˣ) : ℂ) = 1
    rw [this, map_one, Units.val_one]
  · rw [MulChar.ofUnitHom_coe] at h
    exact Units.ext (by simpa [φ] using h)

theorem sum_Htil_unit (H : Subgroup (ZMod q)ˣ) (v : (ZMod q)ˣ) :
    ∑ χ ∈ Htil H, χ (v : ZMod q) = if v ∈ H then ((Htil H).card : ℂ) else 0 := by
  split_ifs with hv
  · rw [sum_congr rfl fun χ hχ => mem_Htil.1 hχ v hv]
    simp
  · obtain ⟨χ₁, h₁, hne⟩ := exists_Htil_ne_one H hv
    set S := ∑ χ ∈ Htil H, χ (v : ZMod q)
    have hS : S = χ₁ (v : ZMod q) * S := by
      rw [mul_sum]
      refine sum_nbij' (fun χ => χ₁⁻¹ * χ) (fun χ => χ₁ * χ) ?_ ?_ ?_ ?_ ?_
      · intro χ hχ
        refine mem_Htil.2 fun u hu => ?_
        rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', mem_Htil.1 h₁ u hu,
          mem_Htil.1 hχ u hu, inv_one, mul_one]
      · intro χ hχ
        refine mem_Htil.2 fun u hu => ?_
        rw [MulChar.mul_apply, mem_Htil.1 h₁ u hu, mem_Htil.1 hχ u hu, mul_one]
      · intro χ _; simp
      · intro χ _; simp
      · intro χ _
        simp only [MulChar.mul_apply, MulChar.inv_apply_eq_inv']
        have h0 : χ₁ (v : ZMod q) ≠ 0 := by rw [← MulChar.coe_toUnitHom]; exact Units.ne_zero _
        field_simp
    have h1 : (1 - χ₁ (v : ZMod q)) * S = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

/-- The coset indicator: `Σ_{χ ∈ H̃} χ(a⁻¹) χ(n) = |H̃| · 1[(n, q) = 1, a⁻¹ n ∈ H]`. -/
theorem sum_Htil_coset (H : Subgroup (ZMod q)ˣ) (a : (ZMod q)ˣ) (n : ℕ) :
    ∑ χ ∈ Htil H, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * χ n
      = if h : n.Coprime q then
          (if a⁻¹ * ZMod.unitOfCoprime n h ∈ H then ((Htil H).card : ℂ) else 0)
        else 0 := by
  have key : ∀ hc : n.Coprime q, ∑ χ ∈ Htil H, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * χ n
      = ∑ χ ∈ Htil H, χ ((a⁻¹ * ZMod.unitOfCoprime n hc : (ZMod q)ˣ) : ZMod q) := fun hc =>
    sum_congr rfl fun χ _ => by rw [Units.val_mul, map_mul, ZMod.coe_unitOfCoprime]
  split_ifs with hc hm
  · rw [key hc, sum_Htil_unit H, if_pos hm]
  · rw [key hc, sum_Htil_unit H, if_neg hm]
  · refine sum_eq_zero fun χ _ => ?_
    have : ¬ IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).1 h)
    rw [MulChar.map_nonunit χ this, mul_zero]

/-- `Re Σ_{χ ∈ H̃, χ ≠ 1} χ(n) ≥ −1`. -/
theorem re_sum_Htil_ne_one_ge (H : Subgroup (ZMod q)ˣ) (n : ℕ) :
    -1 ≤ (∑ χ ∈ (Htil H).erase 1, χ n).re := by
  have hsplit := Finset.add_sum_erase (Htil H) (fun χ : DirichletCharacter ℂ q => χ n)
    (one_mem_Htil H)
  have htot := sum_Htil_coset H 1 n
  simp only [inv_one, Units.val_one, map_one, one_mul] at htot
  have hre : (∑ χ ∈ Htil H, χ n).re ≥ 0 := by
    rw [htot]
    split_ifs <;> simp
  have h1 : ((1 : DirichletCharacter ℂ q) n).re ≤ 1 := by
    have := Complex.re_le_norm ((1 : DirichletCharacter ℂ q) n)
    have := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) n
    linarith
  rw [← hsplit, Complex.add_re] at hre
  linarith

end LLS.Thm14

end

section


/-!
# Upper bound for the principal log-weighted sum under GRH

`Σ_{n ≤ x} Λ(n) log(x/n) ≤ x + (3/20)√x + 4 log x + 2`, by the summation by parts of
`LLS.psiLog_ge` run the other way: `T(N) ≤ G⁺(N) = N²/2 + N√N/20 + 3N` and `(N + ½) a_N ≤ 1 + a_N/2`.
-/

namespace LLS.Thm14

open ArithmeticFunction Erdos985 Finset LLS

/-- `G⁺(N) = N²/2 + N√N/20 + 3N`. -/
noncomputable def GP (N : ℕ) : ℝ := (N : ℝ) ^ 2 / 2 + N * √(N : ℝ) / 20 + 3 * N

lemma TN_le_GP (hGRH : DirichletLNonvanishingRightOfHalf) (N : ℕ) : TN N ≤ GP N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [TN, GP]
  have h := (abs_le.1 (Analytic.bach_principal_of_GRH hGRH N hN)).2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : TN N = N * ∑ n ∈ range N, (Λ n : ℝ) * (1 - (n : ℝ) / N) := by
    unfold TN; rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; field_simp
  rw [e]
  unfold GP
  have := mul_le_mul_of_nonneg_left (show ∑ n ∈ range N, (Λ n : ℝ) * (1 - (n : ℝ) / N)
    ≤ (N : ℝ) / 2 + √(N : ℝ) / 20 + 3 by linarith) hN0.le
  nlinarith

/-- `Σ_{n ≤ x} Λ(n) log(x/n) ≤ x + (3/20)√x + 4 log x + 2` under GRH. -/
theorem psiLog_le (hGRH : DirichletLNonvanishingRightOfHalf) (x : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.range (x + 1), (Λ n : ℝ) * Real.log ((x : ℝ) / n)
      ≤ (x : ℝ) + 3 / 20 * √(x : ℝ) + 4 * Real.log x + 2 := by
  have hlog2 := Real.log_two_lt_d9
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · have : x = 1 := by omega
    subst this
    simp [sum_range_succ]
    norm_num
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
  rw [psiLog_eq]
  set F : ℕ → ℝ := fun N => GP N - TN N
  have hsplit : ∑ N ∈ range (k + 2), (∑ n ∈ range (N + 1), (Λ n : ℝ)) * aN N
      = ∑ N ∈ range (k + 2), (GP (N + 1) - GP N) * aN N
        - ∑ N ∈ range (k + 2), (F (N + 1) - F N) * aN N := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun N _ => ?_
    rw [← TN_succ]; simp only [F]; ring
  rw [hsplit]
  have hab := abel_ge F aN aN_zero (fun N _ => by simp only [F]; linarith [TN_le_GP hGRH N])
    (fun N hN => aN_anti hN) k
  have hF1 : F 1 = 71 / 20 := by simp [F, TN, GP]; norm_num
  have ha1 : aN 1 = Real.log 2 := by simp [aN]; norm_num
  have hFx : 0 ≤ F (k + 2) * aN (k + 1) :=
    mul_nonneg (by simp only [F]; linarith [TN_le_GP hGRH (k + 2)]) (aN_nonneg _)
  rw [hF1, ha1] at hab
  have hG : ∑ N ∈ range (k + 2), (GP (N + 1) - GP N) * aN N
      ≤ ((k + 2 : ℕ) : ℝ) - 1 + 7 / 2 * Real.log ((k + 2 : ℕ) : ℝ)
        + 3 / 20 * √((k + 2 : ℕ) : ℝ) := by
    rw [sum_range_succ' _ (k + 1), aN_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ range (k + 1), (GP (j + 1 + 1) - GP (j + 1)) * aN (j + 1)
        ≤ 1 + 7 / 2 * (Real.log ((j + 1 : ℕ) + 1 : ℝ) - Real.log ((j + 1 : ℕ) : ℝ))
          + 3 / 20 * (√(((j + 1 : ℕ) : ℝ) + 1) - √((j + 1 : ℕ) : ℝ))
          + 3 / 20 * (1 / √((j + 1 : ℕ) : ℝ) - 1 / √(((j + 1 : ℕ) : ℝ) + 1)) := by
      intro j _
      set N := j + 1 with hNdef
      have hN : 1 ≤ N := by omega
      have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      set u := √(N : ℝ)
      set v := √((N : ℝ) + 1)
      have hu : 1 ≤ u := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hN0
      have hu2 : u ^ 2 = N := Real.sq_sqrt (by linarith)
      have hv2 : v ^ 2 = N + 1 := Real.sq_sqrt (by linarith)
      have hv0 : 0 < v := Real.sqrt_pos.2 (by linarith)
      have hvu : u ≤ v := Real.sqrt_le_sqrt (by linarith)
      have hcube := cube_diff_le hu (by rw [hv2, hu2]) hv0
      have hG : GP (N + 1) - GP N = ((N : ℝ) + 1 / 2) + 3 + (v ^ 3 - u ^ 3) / 20 := by
        unfold GP
        have e1 : (((N + 1 : ℕ) : ℝ)) * √((N + 1 : ℕ) : ℝ) = v ^ 3 := by
          push_cast; rw [pow_succ, hv2]
        have e2 : (N : ℝ) * √(N : ℝ) = u ^ 3 := by rw [pow_succ, hu2]
        rw [e1, e2]; push_cast; ring
      have ha2 := aN_le hN
      have ha0 := aN_nonneg N
      have hd0 : 0 ≤ v ^ 3 - u ^ 3 := by nlinarith [pow_le_pow_left₀ (by linarith) hvu 3]
      have hNa : (N : ℝ) * aN N ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ha2 (show (0 : ℝ) ≤ N by positivity)
        rwa [show (N : ℝ) * (1 / N) = 1 by field_simp] at this
      have hcub : (v ^ 3 - u ^ 3) * aN N ≤ (v ^ 3 - u ^ 3) / u ^ 2 := by
        rw [hu2, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left ha2 hd0
      have haeq : aN N = Real.log ((N : ℝ) + 1) - Real.log N := rfl
      rw [hG]
      have : (((N : ℝ) + 1 / 2) + 3 + (v ^ 3 - u ^ 3) / 20) * aN N
          = (N : ℝ) * aN N + 7 / 2 * aN N + (v ^ 3 - u ^ 3) * aN N / 20 := by ring
      rw [this, ← haeq]
      linarith
    refine le_trans (sum_le_sum hterm) ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have t1 := Finset.sum_range_sub (fun j : ℕ => Real.log ((j + 1 : ℕ) : ℝ)) (k + 1)
    have t2 := Finset.sum_range_sub (fun j : ℕ => √((j + 1 : ℕ) : ℝ)) (k + 1)
    have t3 := Finset.sum_range_sub (fun j : ℕ => 1 / √((j + 1 : ℕ) : ℝ)) (k + 1)
    simp only [Nat.cast_add, Nat.cast_one, zero_add, Real.log_one, Real.sqrt_one,
      div_one] at t1 t2 t3 ⊢
    have e1 : ∑ j ∈ range (k + 1), (Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1))
        = Real.log ((k : ℝ) + 1 + 1) := by rw [t1]; simp
    have e2 : ∑ j ∈ range (k + 1), (√((j : ℝ) + 1 + 1) - √((j : ℝ) + 1))
        = √((k : ℝ) + 1 + 1) - 1 := by rw [t2]
    have e3 : ∑ j ∈ range (k + 1), (1 / √((j : ℝ) + 1) - 1 / √((j : ℝ) + 1 + 1))
        = 1 - 1 / √((k : ℝ) + 1 + 1) := by
      have h := congrArg Neg.neg t3
      rw [← Finset.sum_neg_distrib] at h
      convert h using 1
      · exact sum_congr rfl fun j _ => by ring
      · ring
    rw [e1, e2, e3, sum_const, card_range, nsmul_eq_mul, mul_one]
    have : 0 ≤ 1 / √((k : ℝ) + 1 + 1) := by positivity
    push_cast
    simp only [show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring] at *
    linarith
  have hl0 : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  push_cast at hG hab hFx hl0 ⊢
  nlinarith

end LLS.Thm14

end

section


/-!
# The prime powers `p^k ≤ s²`, `k ≥ 2`

`Σ_{n ≤ s², n = p^k, k ≥ 2} Λ(n) log(s²/n) ≤ 2 Σ_{m ≤ s} Λ(m) log(s/m) + 2 Σ_{m ≤ N} Λ(m) log(N/m)`
whenever `s² ≤ 2N²`. Write `n = p^k`, `m = p^⌊k/2⌋`: for even `k`, `n = m²` and the term is
`2Λ(m) log(s/m)`; for odd `k`, `n = m²p` with `p ≥ 2`, and the term is at most `2Λ(m) log(N/m)`.
Both maps `n ↦ m` are injective.
-/

namespace LLS.Thm14

open Finset ArithmeticFunction

/-- `p^⌊k/2⌋` for `n = p^k`. -/
def halfPow (n : ℕ) : ℕ := n.minFac ^ (n.factorization n.minFac / 2)

lemma pp_repr {n : ℕ} (h : IsPrimePow n) :
    n.minFac.Prime ∧ 0 < n.factorization n.minFac ∧ n.minFac ^ n.factorization n.minFac = n := by
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).1 h
  rw [Nat.Prime.pow_minFac hr hk.ne', hr.factorization_pow, Finsupp.single_eq_same]
  exact ⟨hr, hk, rfl⟩

lemma two_le_exp {n : ℕ} (h : IsPrimePow n) (hnp : ¬ n.Prime) : 2 ≤ n.factorization n.minFac := by
  obtain ⟨hp, hk, he⟩ := pp_repr h
  by_contra h2
  have : n.factorization n.minFac = 1 := by omega
  rw [this, pow_one] at he
  exact hnp (he ▸ hp)

lemma vonMangoldt_pow_eq {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    (Λ (p ^ j) : ℝ) = Real.log p := by
  rw [vonMangoldt_apply_pow hj, vonMangoldt_apply_prime hp]

lemma minFac_halfPow {n : ℕ} (h : IsPrimePow n) (hnp : ¬ n.Prime) :
    (halfPow n).minFac = n.minFac := by
  obtain ⟨hp, -, -⟩ := pp_repr h
  have := two_le_exp h hnp
  exact Nat.Prime.pow_minFac hp (by omega)

lemma halfPow_even {n : ℕ} (h : IsPrimePow n) (he : Even (n.factorization n.minFac)) :
    halfPow n ^ 2 = n := by
  obtain ⟨-, -, hn⟩ := pp_repr h
  obtain ⟨j, hj⟩ := he
  conv_rhs => rw [← hn]
  unfold halfPow
  rw [← pow_mul, hj]
  congr 1
  omega

lemma halfPow_odd {n : ℕ} (h : IsPrimePow n) (he : ¬ Even (n.factorization n.minFac)) :
    halfPow n ^ 2 * n.minFac = n := by
  obtain ⟨-, -, hn⟩ := pp_repr h
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 he
  conv_rhs => rw [← hn]
  unfold halfPow
  rw [← pow_mul, ← pow_succ, hj]
  congr 1
  omega

theorem sum_sq_pp_le (s N : ℕ) (hs : 1 ≤ s) (hN : s ^ 2 ≤ 2 * N ^ 2) :
    ∑ n ∈ (range (s ^ 2 + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
        (Λ n : ℝ) * Real.log (((s ^ 2 : ℕ) : ℝ) / n)
      ≤ 2 * ∑ m ∈ range (s + 1), (Λ m : ℝ) * Real.log ((s : ℝ) / m)
        + 2 * ∑ m ∈ range (N + 1), (Λ m : ℝ) * Real.log ((N : ℝ) / m) := by
  classical
  set S := (range (s ^ 2 + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  set f : ℕ → ℝ := fun n => (Λ n : ℝ) * Real.log (((s ^ 2 : ℕ) : ℝ) / n)
  set h1 : ℕ → ℝ := fun m => 2 * ((Λ m : ℝ) * Real.log ((s : ℝ) / m))
  set h2 : ℕ → ℝ := fun m => 2 * ((Λ m : ℝ) * Real.log ((N : ℝ) / m))
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have memS : ∀ n ∈ S, n ≤ s ^ 2 ∧ IsPrimePow n ∧ ¬ n.Prime := fun n hn => by
    simp only [S, mem_filter, mem_range] at hn
    exact ⟨Nat.lt_succ_iff.1 hn.1, hn.2⟩
  have hpos : ∀ n ∈ S, 0 < halfPow n := fun n hn => by
    obtain ⟨-, hpp, -⟩ := memS n hn
    exact pow_pos (pp_repr hpp).1.pos _
  have hj : ∀ n ∈ S, n.factorization n.minFac / 2 ≠ 0 := fun n hn => by
    obtain ⟨-, hpp, hnp⟩ := memS n hn
    have := two_le_exp hpp hnp
    omega
  have hΛ : ∀ n ∈ S, (Λ n : ℝ) = Λ (halfPow n) := fun n hn => by
    obtain ⟨-, hpp, hnp⟩ := memS n hn
    obtain ⟨hp, hk, he⟩ := pp_repr hpp
    unfold halfPow
    rw [vonMangoldt_pow_eq hp (hj n hn)]
    conv_lhs => rw [← he]
    rw [vonMangoldt_pow_eq hp hk.ne']
  rw [← sum_filter_add_sum_filter_not S (fun n => Even (n.factorization n.minFac))]
  gcongr
  · -- even exponents
    set Se := S.filter (fun n => Even (n.factorization n.minFac))
    have hinj : Set.InjOn halfPow Se := fun a ha b hb hab => by
      simp only [Se, coe_filter, Set.mem_ofPred_eq] at ha hb
      rw [← halfPow_even (memS a ha.1).2.1 ha.2, ← halfPow_even (memS b hb.1).2.1 hb.2, hab]
    have hle : ∀ n ∈ Se, f n ≤ h1 (halfPow n) := fun n hn => by
      have hn' := (mem_filter.1 hn)
      obtain ⟨-, hpp, -⟩ := memS n hn'.1
      have e := halfPow_even hpp hn'.2
      have hm0 : (0 : ℝ) < halfPow n := by exact_mod_cast hpos n hn'.1
      have e' : (n : ℝ) = (halfPow n : ℝ) ^ 2 := by exact_mod_cast e.symm
      simp only [f, h1]
      rw [hΛ n hn'.1, e']
      push_cast
      rw [show (s : ℝ) ^ 2 / (halfPow n : ℝ) ^ 2 = ((s : ℝ) / halfPow n) ^ 2 by ring,
        Real.log_pow]
      ring_nf; exact le_rfl
    calc ∑ n ∈ Se, f n ≤ ∑ n ∈ Se, h1 (halfPow n) := sum_le_sum hle
      _ = ∑ m ∈ Se.image halfPow, h1 m := (sum_image hinj).symm
      _ ≤ ∑ m ∈ range (s + 1), h1 m := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun m hm _ => ?_
          · intro m hm
            obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
            have hn' := mem_filter.1 hn
            obtain ⟨hns, hpp, -⟩ := memS n hn'.1
            have e := halfPow_even hpp hn'.2
            rw [mem_range, Nat.lt_succ_iff]
            have : halfPow n ^ 2 ≤ s ^ 2 := by rw [e]; exact hns
            exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
          · have := mem_range.1 hm
            exact mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg
              (log_div_nonneg (Nat.lt_succ_iff.1 this)))
      _ = 2 * ∑ m ∈ range (s + 1), (Λ m : ℝ) * Real.log ((s : ℝ) / m) := by
          simp only [h1]; rw [mul_sum]
  · -- odd exponents
    set So := S.filter (fun n => ¬ Even (n.factorization n.minFac))
    have hinj : Set.InjOn halfPow So := fun a ha b hb hab => by
      simp only [So, coe_filter, Set.mem_ofPred_eq] at ha hb
      obtain ⟨-, hpa, hna⟩ := memS a ha.1
      obtain ⟨-, hpb, hnb⟩ := memS b hb.1
      rw [← halfPow_odd hpa ha.2, ← halfPow_odd hpb hb.2, ← minFac_halfPow hpa hna,
        ← minFac_halfPow hpb hnb, hab]
    have hm2 : ∀ n ∈ So, halfPow n ^ 2 ≤ N ^ 2 := fun n hn => by
      have hn' := mem_filter.1 hn
      obtain ⟨hns, hpp, -⟩ := memS n hn'.1
      have e := halfPow_odd hpp hn'.2
      have hp2 := (pp_repr hpp).1.two_le
      nlinarith
    have hle : ∀ n ∈ So, f n ≤ h2 (halfPow n) := fun n hn => by
      have hn' := (mem_filter.1 hn)
      obtain ⟨-, hpp, -⟩ := memS n hn'.1
      have e := halfPow_odd hpp hn'.2
      have hp2 : (2 : ℝ) ≤ n.minFac := by exact_mod_cast (pp_repr hpp).1.two_le
      have hm0 : (0 : ℝ) < halfPow n := by exact_mod_cast hpos n hn'.1
      have hNm : halfPow n ≤ N := (Nat.pow_le_pow_iff_left (by norm_num)).1 (hm2 n hn)
      have hN0 : (0 : ℝ) < N := lt_of_lt_of_le hm0 (by exact_mod_cast hNm)
      have e' : (n : ℝ) = (halfPow n : ℝ) ^ 2 * (n.minFac : ℝ) := by exact_mod_cast e.symm
      simp only [f, h2]
      rw [hΛ n hn'.1, e']
      have hl : Real.log (((s ^ 2 : ℕ) : ℝ) / ((halfPow n : ℝ) ^ 2 * (n.minFac : ℝ)))
          ≤ 2 * Real.log ((N : ℝ) / halfPow n) := by
        rw [← Real.log_rpow (by positivity), Real.rpow_two]
        refine Real.log_le_log (by positivity) ?_
        have hsN : ((s : ℝ)) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hN
        push_cast
        have hp0 : (0 : ℝ) < n.minFac := by linarith
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (halfPow n : ℝ), mul_le_mul_of_nonneg_left hp2
          (sq_nonneg ((N : ℝ)))]
      have := mul_le_mul_of_nonneg_left hl (vonMangoldt_nonneg (n := halfPow n))
      linarith
    calc ∑ n ∈ So, f n ≤ ∑ n ∈ So, h2 (halfPow n) := sum_le_sum hle
      _ = ∑ m ∈ So.image halfPow, h2 m := (sum_image hinj).symm
      _ ≤ ∑ m ∈ range (N + 1), h2 m := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun m hm _ => ?_
          · intro m hm
            obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
            rw [mem_range, Nat.lt_succ_iff]
            exact (Nat.pow_le_pow_iff_left (by norm_num)).1 (hm2 n hn)
          · have := mem_range.1 hm
            exact mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg
              (log_div_nonneg (Nat.lt_succ_iff.1 this)))
      _ = 2 * ∑ m ∈ range (N + 1), (Λ m : ℝ) * Real.log ((N : ℝ) / m) := by
          simp only [h2]; rw [mul_sum]

end LLS.Thm14

end

section






/-!
# The main inequality for LLS Theorem 1.4

Let `m = |H̃|`, `s ≥ 31622`, `X = s²`, `s² ≤ 2N²`, and suppose no prime `p ≤ X` lies in the
coset `aH`. Then (`LLS.Thm14.main_ineq`)

  `X − (3/20)s − 3 log X − 3 − Σ_{p ∣ q} llp(X, p)
     ≤ m (2ψ⁺(s) + 2ψ⁺(N)) + (m − 1) Pc + 2A P₂(X)`,

with `ψ⁺(y) = y + (3/20)√y + 4 log y + 2`. The left side bounds `Re S(X, χ₀)` from below; by
orthogonality `m Σ_{n ≤ X, n ∈ aH} Λ(n) log(X/n) = Σ_{χ ∈ H̃} χ(a⁻¹) S(X, χ)`, whose left side
only sees prime powers `p^k`, `k ≥ 2` (LLS (4.10)), and the non-principal characters are bounded
by `LLS.Thm14.norm_logSum_char`; their Cesàro sums add up to at least `−P₂(X)`.
-/

namespace LLS.Thm14

open Complex ArithmeticFunction Finset Erdos985

/-- `ψ⁺(y) = y + (3/20)√y + 4 log y + 2`. -/
noncomputable def psiU (y : ℝ) : ℝ := y + 3 / 20 * √y + 4 * Real.log y + 2

lemma P2sum_eq_succ (x : ℕ) :
    LLS.P2sum x = ∑ n ∈ range (x + 1), (Λ n : ℝ) * (1 / (n : ℝ) * (1 - (n : ℝ) / x)) := by
  rw [LLS.P2sum, sum_range_succ]
  have hlast : (Λ x : ℝ) * (1 / (x : ℝ) * (1 - (x : ℝ) / x)) = 0 := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      simp [div_self this]
  rw [hlast, add_zero]
  refine sum_congr rfl fun n _ => ?_
  ring

theorem main_ineq (hGRH : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    (H : Subgroup (ZMod q)ˣ) (a : (ZMod q)ˣ) (s N : ℕ) (hs : 31622 ≤ s) (hN : s ^ 2 ≤ 2 * N ^ 2)
    (hno : ∀ p ≤ s ^ 2, p.Prime → ∀ hp : p.Coprime q, a⁻¹ * ZMod.unitOfCoprime p hp ∉ H) :
    ((s ^ 2 : ℕ) : ℝ) - 3 / 20 * s - 3 * Real.log ((s ^ 2 : ℕ) : ℝ) - 3
        - ∑ p ∈ q.primeFactors, llp (s ^ 2) p
      ≤ ((Htil H).card : ℝ) * (2 * psiU s + 2 * psiU N)
        + (((Htil H).card : ℝ) - 1) * Pc (Real.log q) s (Real.log ((s ^ 2 : ℕ) : ℝ))
        + 2 * Acoef s * LLS.P2sum (s ^ 2) := by
  classical
  set X := s ^ 2 with hXdef
  set m := (Htil H).card with hm
  have hq0 : q ≠ 0 := NeZero.ne q
  have hsR : (31622 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hXR : ((X : ℕ) : ℝ) = (s : ℝ) ^ 2 := by rw [hXdef]; push_cast; ring
  have hsqX : √((X : ℕ) : ℝ) = s := by rw [hXR, Real.sqrt_sq hs0.le]
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; nlinarith
    · exact h
  have hA0 : 0 ≤ Acoef s := by unfold Acoef; positivity
  set w : ℕ → ℝ := fun n => Real.log ((X : ℝ) / n)
  -- the coset sum
  set T := ∑ n ∈ range (X + 1), (Λ n : ℝ) * w n
      * (if h : n.Coprime q then (if a⁻¹ * ZMod.unitOfCoprime n h ∈ H then (1 : ℝ) else 0)
          else 0) with hT
  have horth : ∑ χ ∈ Htil H, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * LLS.logSum χ X
      = ((m * T : ℝ) : ℂ) := by
    simp only [LLS.logSum, mul_sum]
    rw [sum_comm]
    rw [hT, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    have e : ∑ χ ∈ Htil H, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * ((Λ n : ℂ) * χ n * (w n : ℂ))
        = (Λ n : ℂ) * (w n : ℂ) * ∑ χ ∈ Htil H, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * χ n := by
      rw [mul_sum]; refine sum_congr rfl fun χ _ => by ring
    simp only [w] at e ⊢
    rw [e, sum_Htil_coset]
    split_ifs <;> push_cast <;> ring
  -- upper bound for `T`
  have hT2 : T ≤ 2 * psiU s + 2 * psiU N := by
    have h1 : T ≤ ∑ n ∈ (range (X + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
        (Λ n : ℝ) * Real.log (((X : ℕ) : ℝ) / n) := by
      rw [hT, sum_filter]
      refine sum_le_sum fun n hn => ?_
      have hnx : n ≤ X := Nat.lt_succ_iff.1 (mem_range.1 hn)
      have hlw : 0 ≤ (Λ n : ℝ) * w n := mul_nonneg vonMangoldt_nonneg (log_div_nonneg hnx)
      by_cases hpp : IsPrimePow n ∧ ¬ n.Prime
      · rw [if_pos hpp]
        split_ifs <;> simp [w] <;> nlinarith
      · rw [if_neg hpp]
        by_cases hΛ : (Λ n : ℝ) = 0
        · simp [hΛ]
        · have hp : IsPrimePow n := by
            by_contra h; exact hΛ (by rw [vonMangoldt_apply, if_neg h])
          have hpr : n.Prime := by by_contra h; exact hpp ⟨hp, h⟩
          split_ifs with hc hmem
          · exact absurd hmem (hno n hnx hpr hc)
          · simp
          · simp
    have h2 := sum_sq_pp_le s N (by omega) hN
    have h3 := psiLog_le hGRH s (by omega)
    have h4 := psiLog_le hGRH N hN1
    unfold psiU
    rw [← hXdef] at h2
    linarith
  -- the principal character
  have hprin : ((X : ℕ) : ℝ) - 3 / 20 * s - 3 * Real.log ((X : ℕ) : ℝ) - 3
      - ∑ p ∈ q.primeFactors, llp X p ≤ (LLS.logSum (1 : DirichletCharacter ℂ q) X).re := by
    have hPL := LLS.psiLog_ge hGRH X hX1
    rw [hsqX] at hPL
    have := LLS.sum_re_ge (1 : DirichletCharacter ℂ q) dvd_rfl hq0 X
      (fun n => Real.log ((X : ℝ) / n)) (fun n hn => log_div_nonneg hn)
      (fun n _ hc => by
        have : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 hc
        exact MulChar.one_apply this)
    have hempty : q.primeFactors.filter (fun p => ¬ p ∣ q) = ∅ :=
      filter_eq_empty_iff.2 fun p hp => not_not.2 (Nat.dvd_of_mem_primeFactors hp)
    rw [hempty, sum_empty] at this
    rw [LLS.re_logSum_eq]
    simp only [llp] at *
    linarith
  -- the non-principal characters
  have h1mem := one_mem_Htil H
  set E := (Htil H).erase 1
  have hcardE : (E.card : ℝ) = (m : ℝ) - 1 := by
    have : 1 ≤ m := card_pos.2 ⟨1, h1mem⟩
    rw [card_erase_of_mem h1mem, ← hm, Nat.cast_sub this, Nat.cast_one]
  have hnp : ∑ χ ∈ E, ‖LLS.logSum χ X‖
      ≤ ∑ χ ∈ E, (Pc (Real.log q) s (Real.log ((X : ℕ) : ℝ))
          - 2 * Acoef s * (LLS.cesShift χ X).re) :=
    sum_le_sum fun χ hχ => norm_logSum_char hGRH χ (ne_of_mem_erase hχ) s hs
  have hces : -(LLS.P2sum X) ≤ ∑ χ ∈ E, (LLS.cesShift χ X).re := by
    simp only [cesShift_eq_succ]
    rw [← Complex.re_sum, sum_comm, Complex.re_sum, P2sum_eq_succ, ← sum_neg_distrib]
    refine sum_le_sum fun n hn => ?_
    have hnx : n ≤ X := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have hw : 0 ≤ (Λ n : ℝ) * (1 / (n : ℝ) * (1 - (n : ℝ) / X)) :=
      mul_nonneg vonMangoldt_nonneg (ces_weight_nonneg hnx)
    have e : ∑ χ ∈ E, (Λ n : ℂ) * χ n * ((1 / (n : ℝ) * (1 - (n : ℝ) / X) : ℝ) : ℂ)
        = (((Λ n : ℝ) * (1 / (n : ℝ) * (1 - (n : ℝ) / X)) : ℝ) : ℂ) * ∑ χ ∈ E, χ n := by
      rw [mul_sum]; refine sum_congr rfl fun χ _ => ?_; push_cast; ring
    rw [e, Complex.re_ofReal_mul]
    have := re_sum_Htil_ne_one_ge H n
    nlinarith
  -- combine
  have hsplit := add_sum_erase (Htil H)
    (fun χ => χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * LLS.logSum χ X) h1mem
  rw [horth] at hsplit
  have hre := congrArg Complex.re hsplit
  rw [Complex.add_re, Complex.ofReal_re] at hre
  simp only [MulChar.one_apply_coe, one_mul] at hre
  have hbound : -(∑ χ ∈ E, ‖LLS.logSum χ X‖)
      ≤ (∑ χ ∈ E, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * LLS.logSum χ X).re := by
    have h := (Complex.abs_re_le_norm (∑ χ ∈ E, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * LLS.logSum χ X))
    have h2 : ‖∑ χ ∈ E, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * LLS.logSum χ X‖
        ≤ ∑ χ ∈ E, ‖LLS.logSum χ X‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      have := DirichletCharacter.norm_le_one χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q)
      have := norm_nonneg (LLS.logSum χ X)
      nlinarith
    have := neg_abs_le (∑ χ ∈ E, χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * LLS.logSum χ X).re
    linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcardE, ← mul_sum] at hnp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmT := mul_le_mul_of_nonneg_left hT2 hm0
  have hAc := mul_le_mul_of_nonneg_left hces (show 0 ≤ 2 * Acoef s by linarith)
  linarith

end LLS.Thm14

end

section


/-!
# From the main inequality to a two-variable condition

With `S = s ≥ 31622`, `l = log s²`, `u = h − 1 ≥ 1`, `uL ≤ S` and `ω(q) ≤ 10 + L/log 30`,
`LLS.Thm14.reduce` shows that the right side of `LLS.Thm14.main_ineq` (with `m ≤ h`, the bound
`Σ_{p ∣ q} llp ≤ ω (l − ½ log 2)²/2` and `LLS.Sharp.P2sum_le_sharp`) is below `X = S²` as soon as

  `S (S − uL) > S (3.42 + 2.391u + 3.127 l) + u (1.5 l² + 22.93 l + 21.25)
      + 5 l² + 9.0004 l + 3 + 0.14706 l² L`.  (★)
-/

namespace LLS.Thm14

open Real

lemma Acoef_bounds {S : ℝ} (hS : 31622 ≤ S) : S ≤ Acoef S ∧ Acoef S ≤ S + 3.0002 := by
  unfold Acoef
  have hS0 : 0 < S := by linarith
  have e : (1 - 1 / S) ^ 2 = (S - 1) ^ 2 / S ^ 2 := by field_simp
  have hS1 : 0 < (S - 1) ^ 2 := by nlinarith
  rw [e, div_div_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hS1]; nlinarith
  · rw [div_le_iff₀ hS1]; nlinarith

lemma sqrt_le_div {S : ℝ} (hS : 31622 ≤ S) : √S ≤ S / 177 := by
  have hS0 : 0 ≤ S := by linarith
  have h177 : (177 : ℝ) ≤ √S := by
    rw [show (177 : ℝ) = √(177 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have := Real.mul_self_sqrt hS0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

lemma Pc_le (L S l : ℝ) (hSR : 31622 ≤ S) (hL : 9.9 ≤ L) (hl : 20 ≤ l) :
    Pc L S l ≤ (S + 3.0002) * L - 1.0268 * S + 1.5 * l ^ 2 + 5.43 * l
      + 1.127 * L * l + 1.25 := by
  obtain ⟨hA1, hA2⟩ := Acoef_bounds hSR
  obtain ⟨-, -, -, -, l1, l2⟩ := LLS.Sharp.consts
  have hS0 : 0 < S := by linarith
  have hsq0 : 0 ≤ 1 / S ^ 2 := by positivity
  have hsq1 : 1 / S ^ 2 ≤ 1 / 10 ^ 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog3 : Real.log 3 ≤ 1.1 := by
    have := LLS.log_le_of_pow 3 1624 1024 (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at this; linarith
  have hlog3nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ Acoef S := by linarith
  unfold Pc
  have hsl : 1 / S ^ 2 ≤ 1 := by linarith
  have hin : (1 - 1 / S ^ 2) * L ≤ L := by
    have e : (1 - 1 / S ^ 2) * L = L - (1 / S ^ 2) * L := by ring
    rw [e]; linarith [mul_nonneg hsq0 hL0]
  have hin0 : 0 ≤ (1 - 1 / S ^ 2) * L := mul_nonneg (by linarith) hL0
  have hY : -1.72 + Real.log 2 * (1 + 1 / S ^ 2) + Real.log 3 / S ^ 2 ≤ -1.0268 := by
    have e : -1.72 + Real.log 2 * (1 + 1 / S ^ 2) + Real.log 3 / S ^ 2
        = -1.72 + Real.log 2 + Real.log 2 * (1 / S ^ 2) + Real.log 3 * (1 / S ^ 2) := by ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left hsq1 (show 0 ≤ Real.log 2 by linarith)
    have a2 := mul_le_mul_of_nonneg_left hsq1 hlog3nn
    have a3 : Real.log 3 * (1 / 10 ^ 8) ≤ 1.1 * (1 / 10 ^ 8) := by linarith
    have a4 : Real.log 2 * (1 / 10 ^ 8) ≤ 1 * (1 / 10 ^ 8) := by linarith
    linarith
  have e : Acoef S * ((1 - 1 / S ^ 2) * L - 1.72 + Real.log 2 * (1 + 1 / S ^ 2)
      + Real.log 3 / S ^ 2) = Acoef S * ((1 - 1 / S ^ 2) * L)
        + Acoef S * (-1.72 + Real.log 2 * (1 + 1 / S ^ 2) + Real.log 3 / S ^ 2) := by ring
  rw [e]
  have k1 : Acoef S * ((1 - 1 / S ^ 2) * L) ≤ (S + 3.0002) * L :=
    mul_le_mul hA2 hin hin0 (by linarith)
  have k2 : Acoef S * (-1.72 + Real.log 2 * (1 + 1 / S ^ 2) + Real.log 3 / S ^ 2)
      ≤ -1.0268 * S := by
    have := mul_le_mul_of_nonneg_left hY hA0
    linarith
  have k3 : (l - Real.log 2 / 2) ^ 2 / 2 + (l - Real.log 3 / 2) ^ 2 / 2 ≤ l ^ 2 := by
    have b1 : (l - Real.log 2 / 2) ^ 2 ≤ l ^ 2 := by
      have : 0 ≤ (Real.log 2 / 2) * (2 * l - Real.log 2 / 2) := mul_nonneg (by linarith) (by linarith)
      linear_combination this
    have b2 : (l - Real.log 3 / 2) ^ 2 ≤ l ^ 2 := by
      have : 0 ≤ (Real.log 3 / 2) * (2 * l - Real.log 3 / 2) := mul_nonneg (by linarith) (by linarith)
      linear_combination this
    linarith
  have k4 : 1 / 2 * l * max (L - 3) (l + 2) ≤ 1 / 2 * L * l + 1 / 2 * l ^ 2 - 1 / 2 * l := by
    calc 1 / 2 * l * max (L - 3) (l + 2) ≤ 1 / 2 * l * ((L - 3) + (l + 2)) :=
          mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (by linarith)
      _ = _ := by ring
  linear_combination k1 + k2 + k3 + k4

set_option maxHeartbeats 400000 in
theorem reduceR (S U L l Nr ω : ℝ) (hSR : 31622 ≤ S) (hU1 : 1 ≤ U) (hL : 9.9 ≤ L)
    (huL : U * L ≤ S) (hl : 20.72 ≤ l) (hlS : Real.log S = l / 2) (hNR : Nr ≤ 0.7072 * S + 1)
    (hN0 : 1 ≤ Nr) (hω : ω ≤ 10 + L / Real.log 30)
    (hstar : S * 3.42 + 2.391 * U * S + 3.127 * l * S + U * (1.5 * l ^ 2 + 22.93 * l + 21.25)
        + 5 * l ^ 2 + 9.0004 * l + 3 + 0.14706 * l ^ 2 * L < S * (S - U * L)) :
    (U + 1) * (2 * psiU S + 2 * psiU Nr) + U * Pc L S l
        + 2 * Acoef S * (l - 1 - eulerMascheroniConstant + 0.25 / S + 12 / S ^ 2)
        + 3 / 20 * S + 3 * l + 3 + ω * (l - Real.log 2 / 2) ^ 2 / 2 < S ^ 2 := by
  have hS0 : 0 < S := by linarith
  obtain ⟨hA1, hA2⟩ := Acoef_bounds hSR
  have hsq := sqrt_le_div hSR
  obtain ⟨g1, g2, p1, p2, l1, l2⟩ := LLS.Sharp.consts
  have hNS : Nr ≤ S := by linarith
  have hsqN : √Nr ≤ √S := Real.sqrt_le_sqrt hNS
  have hlogN : Real.log Nr ≤ l / 2 := by rw [← hlS]; exact Real.log_le_log (by linarith) hNS
  have hT : 2 * psiU S + 2 * psiU Nr ≤ 3.4178 * S + 8 * l + 10 := by
    unfold psiU; rw [hlS]; linarith
  have hT' : (U + 1) * (2 * psiU S + 2 * psiU Nr) ≤ (U + 1) * (3.4178 * S + 8 * l + 10) :=
    mul_le_mul_of_nonneg_left hT (by linarith)
  have hsq0 : 0 ≤ 1 / S ^ 2 := by positivity
  have hsq1 : 1 / S ^ 2 ≤ 1 / 10 ^ 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hL0 : 0 ≤ L := by linarith
  have hPc := Pc_le L S l hSR hL (by linarith)
  have hPc' : U * Pc L S l ≤ U * ((S + 3.0002) * L - 1.0268 * S + 1.5 * l ^ 2 + 5.43 * l
      + 1.127 * L * l + 1.25) := mul_le_mul_of_nonneg_left hPc (by linarith)
  -- `P₂`
  have hP2 : l - 1 - eulerMascheroniConstant + 0.25 / S + 12 / S ^ 2 ≤ l - 1.5767 := by
    have h1 : 0.25 / S ≤ 0.25 / 31622 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hSR
    have h2 : 12 / S ^ 2 = 12 * (1 / S ^ 2) := by ring
    have h3 : 12 * (1 / S ^ 2) ≤ 12 * (1 / 10 ^ 8) := by linarith
    linarith
  have hP2' : 2 * Acoef S * (l - 1 - eulerMascheroniConstant + 0.25 / S + 12 / S ^ 2)
      ≤ 2 * (S + 3.0002) * (l - 1.5767) := by
    have h0 : 0 ≤ l - 1.5767 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ 2 * Acoef S by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * Acoef S ≤ 2 * (S + 3.0002) by linarith) h0
    linarith
  -- `ω`
  have hlog30 : 3.4 ≤ Real.log 30 := by
    have := LLS.log_ge_of_pow 30 5024 1024 (by norm_num) (by decide +kernel)
    push_cast at this; linarith
  have hω' : ω * (l - Real.log 2 / 2) ^ 2 / 2 ≤ (5 + 0.14706 * L) * l ^ 2 := by
    have hq : (l - Real.log 2 / 2) ^ 2 ≤ l ^ 2 := by
      have : 0 ≤ (Real.log 2 / 2) * (2 * l - Real.log 2 / 2) := mul_nonneg (by linarith) (by linarith)
      linear_combination this
    have hLd : L / Real.log 30 ≤ 0.29412 * L := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hlog30 (show 0 ≤ 0.29412 * L by linarith)
      linarith
    rcases le_total 0 ω with h | h
    · have hω2 : ω ≤ 10 + 0.29412 * L := by linarith
      have a1 := mul_le_mul_of_nonneg_left hq h
      have a2 := mul_le_mul_of_nonneg_right hω2 (sq_nonneg l)
      linarith
    · have : ω * (l - Real.log 2 / 2) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
      have : 0 ≤ (5 + 0.14706 * L) * l ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  have hst := hstar
  have hUL1 : 3.0002 * (U * L) ≤ 3.0002 * S := by linarith
  have hUL2 : 1.127 * l * (U * L) ≤ 1.127 * l * S := mul_le_mul_of_nonneg_left huL (by linarith)
  have hU8 : (U + 1) * (8 * l + 10) ≤ U * (16 * l + 20) := by
    have : 0 ≤ (U - 1) * (8 * l + 10) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hUl : 0 ≤ U * l := mul_nonneg (by linarith) (by linarith)
  linarith


theorem reduce (s N u : ℕ) (hs : 31622 ≤ s) (hN : 10000 * N ≤ 7072 * s + 10000) (hN1 : 1 ≤ N)
    (hu : 1 ≤ u) (L : ℝ) (hL : 9.9 ≤ L) (huL : (u : ℝ) * L ≤ s) (ω : ℝ) (hω : ω ≤ 10 + L / Real.log 30)
    (hstar : (s : ℝ) * 3.42 + 2.391 * u * s + 3.127 * Real.log ((s ^ 2 : ℕ) : ℝ) * s
        + u * (1.5 * Real.log ((s ^ 2 : ℕ) : ℝ) ^ 2 + 22.93 * Real.log ((s ^ 2 : ℕ) : ℝ) + 21.25)
        + 5 * Real.log ((s ^ 2 : ℕ) : ℝ) ^ 2 + 9.0004 * Real.log ((s ^ 2 : ℕ) : ℝ) + 3
        + 0.14706 * Real.log ((s ^ 2 : ℕ) : ℝ) ^ 2 * L < (s : ℝ) * ((s : ℝ) - u * L)) :
    ((u : ℝ) + 1) * (2 * psiU s + 2 * psiU N) + u * Pc L s (Real.log ((s ^ 2 : ℕ) : ℝ))
        + 2 * Acoef s * (Real.log ((s ^ 2 : ℕ) : ℝ) - 1 - eulerMascheroniConstant
          + 0.25 / √((s ^ 2 : ℕ) : ℝ) + 12 / ((s ^ 2 : ℕ) : ℝ))
        + 3 / 20 * s + 3 * Real.log ((s ^ 2 : ℕ) : ℝ) + 3
        + ω * (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 2 / 2) ^ 2 / 2
      < ((s ^ 2 : ℕ) : ℝ) := by
  have hSR : (31622 : ℝ) ≤ s := by exact_mod_cast hs
  have hXR : ((s ^ 2 : ℕ) : ℝ) = (s : ℝ) ^ 2 := by push_cast; ring
  have hsqX : √((s ^ 2 : ℕ) : ℝ) = s := by rw [hXR, Real.sqrt_sq (by linarith)]
  have hlS : Real.log (s : ℝ) = Real.log ((s : ℝ) ^ 2) / 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hNR : (N : ℝ) ≤ 0.7072 * s + 1 := by
    have : (10000 : ℝ) * N ≤ 7072 * s + 10000 := by exact_mod_cast hN
    linarith
  rw [hsqX]
  rw [hXR] at hstar ⊢
  exact reduceR s u L _ N ω hSR (by exact_mod_cast hu) hL huL (by rw [← hXR]; exact logX_ge hs) hlS hNR
    (by exact_mod_cast hN1) hω hstar

end LLS.Thm14

end

section


/-!
# The two-variable condition and its cell lemma

`Bf u L = uL + 3(u + 2) + (5/2)(log L)²` is LLS's bound `(h − 1) log q + 3(h + 1)
+ (5/2)(log log q)²` with `u = h − 1`, `L = log q`. When `Bf u L ≥ 31622` we take `s = ⌊Bf⌋`,
and `(★)` follows from

  `Phi2 u L λ ≤ 0.609u + 1.58 + (5/2)(log L)²`,  `λ = log Bf u L`,

with `Phi2 u L λ = 6.254λ + (6λ² + 45.86λ + 21.25)/(L + 3) + (20λ² + 18.0008λ + 3)/31622
+ 0.58824λ²/u`. `LLS.Thm14.cell_of` checks it on a box `[u₁, u₂] × [L₁, L₂]` from rational bounds
at the corners (`log` bounds by integer power comparisons).
-/

namespace LLS.Thm14

open Real

/-- LLS's bound with `u = h − 1`, `L = log q`. -/
noncomputable def Bf (u L : ℝ) : ℝ := u * L + 3 * (u + 2) + 5 / 2 * Real.log L ^ 2

/-- The right side of the two-variable condition. -/
noncomputable def Phi2 (u L lam : ℝ) : ℝ :=
  6.254 * lam + (6 * lam ^ 2 + 45.86 * lam + 21.25) / (L + 3)
    + (20 * lam ^ 2 + 18.0008 * lam + 3) / 31622 + 0.58824 * lam ^ 2 / u

lemma log_ge_nat {y : ℝ} {X k : ℕ} (hX : (X : ℝ) ≤ y) (hk : 2 ^ k ≤ X ^ 1024) (hX0 : 0 < X) :
    (k : ℝ) / 1024 * 0.6931471803 ≤ Real.log y := by
  have h := LLS.log_ge_of_pow X k 1024 (by norm_num) hk
  have : Real.log (X : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast hX0) hX
  push_cast at h
  linarith

lemma log_le_nat {y : ℝ} {X k : ℕ} (hy : 0 < y) (hX : y ≤ (X : ℝ)) (hk : X ^ 1024 ≤ 2 ^ k) :
    Real.log y ≤ (k : ℝ) / 1024 * 0.6931471808 := by
  have hX0 : 0 < X := by exact_mod_cast hy.trans_le hX
  have h := LLS.log_le_of_pow X k 1024 (by norm_num) hX0 hk
  have : Real.log y ≤ Real.log (X : ℝ) := Real.log_le_log hy hX
  push_cast at h
  linarith

lemma Phi2_mono {u L lam u1 L1 lam2 : ℝ} (hu1 : 0 < u1) (hu : u1 ≤ u) (hL1 : 0 < L1)
    (hL : L1 ≤ L) (hlam0 : 0 ≤ lam) (hlam : lam ≤ lam2) :
    Phi2 u L lam ≤ Phi2 u1 L1 lam2 := by
  unfold Phi2
  have hlam20 : 0 ≤ lam2 := hlam0.trans hlam
  have hl2 : lam ^ 2 ≤ lam2 ^ 2 := pow_le_pow_left₀ hlam0 hlam 2
  have h1 : (6 * lam ^ 2 + 45.86 * lam + 21.25) / (L + 3)
      ≤ (6 * lam2 ^ 2 + 45.86 * lam2 + 21.25) / (L1 + 3) :=
    div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
  have h2 : (20 * lam ^ 2 + 18.0008 * lam + 3) / 31622
      ≤ (20 * lam2 ^ 2 + 18.0008 * lam2 + 3) / 31622 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have h3 : 0.58824 * lam ^ 2 / u ≤ 0.58824 * lam2 ^ 2 / u1 :=
    div_le_div₀ (by positivity) (by linarith) hu1 hu
  linarith

/-- One box: either `Bf < 31622` on it, or the corner bounds give the condition. -/
lemma cell_of {u L : ℝ} (u1 u2 L1 L2 bl1 bh2 lam2 : ℝ) (hu1 : 0 < u1) (hL1 : 0 < L1)
    (h1 : u1 ≤ u) (h2 : u ≤ u2) (h3 : L1 ≤ L) (h4 : L ≤ L2)
    (hbl : bl1 ≤ Real.log L) (hbl0 : 0 ≤ bl1) (hbh : Real.log L ≤ bh2)
    (hlam : 31622 ≤ Bf u L → Real.log (Bf u L) ≤ lam2)
    (hcheck : u2 * L2 + 3 * (u2 + 2) + 5 / 2 * bh2 ^ 2 < 31622 ∨
      Phi2 u1 L1 lam2 ≤ 0.609 * u1 + 1.58 + 5 / 2 * bl1 ^ 2)
    (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hb0 : 0 ≤ Real.log L := hbl0.trans hbl
  rcases hcheck with hc | hc
  · exfalso
    have hb2 : Real.log L ^ 2 ≤ bh2 ^ 2 := pow_le_pow_left₀ hb0 hbh 2
    have hu0 : 0 ≤ u := by linarith
    have : u * L ≤ u2 * L2 := mul_le_mul h2 h4 (by linarith) (by linarith)
    unfold Bf at hB
    linarith
  · have hlam0 : 0 ≤ Real.log (Bf u L) := Real.log_nonneg (by linarith)
    have hm := Phi2_mono hu1 h1 hL1 h3 hlam0 (hlam hB)
    have hb2 : bl1 ^ 2 ≤ Real.log L ^ 2 := pow_le_pow_left₀ hbl0 hbl 2
    linarith

/-- The `log Bf` bound from a natural upper bound `M` of the corner value. -/
lemma lam_of {u L : ℝ} (u2 L2 bh2 : ℝ) (M k : ℕ) (h2 : u ≤ u2) (h4 : L ≤ L2) (hu0 : 0 ≤ u)
    (hL0 : 0 ≤ L)
    (hb0 : 0 ≤ Real.log L) (hbh : Real.log L ≤ bh2)
    (hM : u2 * L2 + 3 * (u2 + 2) + 5 / 2 * bh2 ^ 2 ≤ M) (hk : M ^ 1024 ≤ 2 ^ k)
    (hB : 31622 ≤ Bf u L) : Real.log (Bf u L) ≤ (k : ℝ) / 1024 * 0.6931471808 := by
  refine log_le_nat (by linarith) ?_ hk
  have hb2 : Real.log L ^ 2 ≤ bh2 ^ 2 := pow_le_pow_left₀ hb0 hbh 2
  have : u * L ≤ u2 * L2 := mul_le_mul h2 h4 hL0 (by linarith)
  unfold Bf
  linarith

end LLS.Thm14

end

section


/-!
# Boxes for the two-variable condition, `1 ≤ u ≤ 10^5`, `9.9 ≤ L ≤ 10^30`

Generated by `scripts/emit_thm14.py`. A leaf either has `Bf < 31622` at its upper corner (no
point of it is in the range `Bf ≥ 31622`), or satisfies `LLS.Thm14.cell_of` at its corners.
65 nodes.
-/

set_option exponentiation.threshold 2048

namespace LLS.Thm14.Cells
open LLS.Thm14

theorem n4 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 9) (k := 3246) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 215) (k := 7935) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (3246 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (18 : ℝ) (99 / 10 : ℝ) (215 : ℝ) _ _ ((12255 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (18 : ℝ) (215 : ℝ) _ 4003 12255 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n7 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 215) (k := 7934) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 3718) (k := 12145) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (7934 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (4 : ℝ) (215 : ℝ) (3718 : ℝ) _ _ ((14212 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (4 : ℝ) (3718 : ℝ) _ 15059 14212 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n10 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (2 : ℝ)) (h3 : (3718 : ℝ) ≤ L) (h4 : L ≤ (26141 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 3718) (k := 12144) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 26141) (k := 15027) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (12144 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (2 : ℝ) (3718 : ℝ) (26141 : ℝ) _ _ ((16058 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (2 : ℝ) (26141 : ℝ) _ 52553 16058 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n11 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (2 : ℝ)) (h3 : (26141 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 26141) (k := 15026) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 291917) (k := 18591) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (15026 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (2 : ℝ) (26141 : ℝ) (291917 : ℝ) _ _ ((19616 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (2 : ℝ) (291917 : ℝ) _ 584242 19616 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n9 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (2 : ℝ)) (h3 : (3718 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (26141 : ℝ) with h | h
  · exact n10 u L h1 h2 h3 h hB
  · exact n11 u L h1 h2 h h4 hB

theorem n12 (u L : ℝ) (h1 : (2 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (3718 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 3718) (k := 12144) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 291917) (k := 18591) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (12144 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (2 : ℝ) (4 : ℝ) (3718 : ℝ) (291917 : ℝ) _ _ ((20640 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (4 : ℝ) (291917 : ℝ) _ 1168082 20640 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n8 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (3718 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (2 : ℝ) with h | h
  · exact n9 u L h1 h h3 h4 hB
  · exact n12 u L h h2 h3 h4 hB

theorem n6 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (3718 : ℝ) with h | h
  · exact n7 u L h1 h2 h3 h hB
  · exact n8 u L h1 h2 h h4 hB

theorem n15 (u L : ℝ) (h1 : (4 : ℝ) ≤ u) (h2 : u ≤ (8 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 215) (k := 7934) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 3718) (k := 12145) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (7934 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (4 : ℝ) (8 : ℝ) (215 : ℝ) (3718 : ℝ) _ _ ((15227 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (8 : ℝ) (3718 : ℝ) _ 29943 15227 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n17 (u L : ℝ) (h1 : (8 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (769 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 215) (k := 7934) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 769) (k := 9817) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (7934 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (8 : ℝ) (18 : ℝ) (215 : ℝ) (769 : ℝ) _ _ ((14106 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (18 : ℝ) (769 : ℝ) _ 14013 14106 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n18 (u L : ℝ) (h1 : (8 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (769 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 769) (k := 9816) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 3718) (k := 12145) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (9816 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (8 : ℝ) (18 : ℝ) (769 : ℝ) (3718 : ℝ) _ _ ((16421 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (18 : ℝ) (3718 : ℝ) _ 67153 16421 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n16 (u L : ℝ) (h1 : (8 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (769 : ℝ) with h | h
  · exact n17 u L h1 h2 h3 h hB
  · exact n18 u L h1 h2 h h4 hB

theorem n14 (u L : ℝ) (h1 : (4 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (8 : ℝ) with h | h
  · exact n15 u L h1 h h3 h4 hB
  · exact n16 u L h h2 h3 h4 hB

theorem n19 (u L : ℝ) (h1 : (4 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (3718 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 3718) (k := 12144) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 291917) (k := 18591) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (12144 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (4 : ℝ) (18 : ℝ) (3718 : ℝ) (291917 : ℝ) _ _ ((22862 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (18 : ℝ) (291917 : ℝ) _ 5254962 22862 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n13 (u L : ℝ) (h1 : (4 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (3718 : ℝ) with h | h
  · exact n14 u L h1 h2 h3 h hB
  · exact n19 u L h1 h2 h h4 hB

theorem n5 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (4 : ℝ) with h | h
  · exact n6 u L h1 h h3 h4 hB
  · exact n13 u L h h2 h3 h4 hB

theorem n3 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (215 : ℝ) with h | h
  · exact n4 u L h1 h2 h3 h hB
  · exact n5 u L h1 h2 h h4 hB

theorem n22 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (75 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 9) (k := 3246) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 215) (k := 7935) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (3246 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (18 : ℝ) (75 : ℝ) (99 / 10 : ℝ) (215 : ℝ) _ _ ((14341 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (75 : ℝ) (215 : ℝ) _ 16429 14341 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n24 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (33 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 9) (k := 3246) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 33) (k := 5166) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (3246 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (75 : ℝ) (316 : ℝ) (99 / 10 : ℝ) (33 : ℝ) _ _ ((13802 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (316 : ℝ) (33 : ℝ) _ 11413 13802 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n27 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (154 : ℝ)) (h3 : (33 : ℝ) ≤ L) (h4 : L ≤ (76 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 33) (k := 5165) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 76) (k := 6398) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (5165 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (75 : ℝ) (154 : ℝ) (33 : ℝ) (76 : ℝ) _ _ ((13903 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (154 : ℝ) (76 : ℝ) _ 12219 13903 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n28 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (154 : ℝ)) (h3 : (76 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 76) (k := 6397) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 215) (k := 7935) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (6397 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (75 : ℝ) (154 : ℝ) (76 : ℝ) (215 : ℝ) _ _ ((15400 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (154 : ℝ) (215 : ℝ) _ 33651 15400 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n26 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (154 : ℝ)) (h3 : (33 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (76 : ℝ) with h | h
  · exact n27 u L h1 h2 h3 h hB
  · exact n28 u L h1 h2 h h4 hB

theorem n29 (u L : ℝ) (h1 : (154 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (33 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 33) (k := 5165) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 215) (k := 7935) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (5165 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (154 : ℝ) (316 : ℝ) (33 : ℝ) (215 : ℝ) _ _ ((16460 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (316 : ℝ) (215 : ℝ) _ 68967 16460 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n25 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (33 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (154 : ℝ) with h | h
  · exact n26 u L h1 h h3 h4 hB
  · exact n29 u L h h2 h3 h4 hB

theorem n23 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (33 : ℝ) with h | h
  · exact n24 u L h1 h2 h3 h hB
  · exact n25 u L h1 h2 h h4 hB

theorem n21 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (75 : ℝ) with h | h
  · exact n22 u L h1 h h3 h4 hB
  · exact n23 u L h h2 h3 h4 hB

theorem n34 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (37 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (769 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 215) (k := 7934) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 769) (k := 9817) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (7934 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (18 : ℝ) (37 : ℝ) (215 : ℝ) (769 : ℝ) _ _ ((15164 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (37 : ℝ) (769 : ℝ) _ 28681 15164 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inl (by norm_num)) hB

theorem n35 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (37 : ℝ)) (h3 : (769 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 769) (k := 9816) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 3718) (k := 12145) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (9816 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (18 : ℝ) (37 : ℝ) (769 : ℝ) (3718 : ℝ) _ _ ((17483 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (37 : ℝ) (3718 : ℝ) _ 137852 17483 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n33 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (37 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (769 : ℝ) with h | h
  · exact n34 u L h1 h2 h3 h hB
  · exact n35 u L h1 h2 h h4 hB

theorem n36 (u L : ℝ) (h1 : (37 : ℝ) ≤ u) (h2 : u ≤ (75 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 215) (k := 7934) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 3718) (k := 12145) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (7934 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (37 : ℝ) (75 : ℝ) (215 : ℝ) (3718 : ℝ) _ _ ((18526 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (75 : ℝ) (3718 : ℝ) _ 279250 18526 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n32 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (75 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (37 : ℝ) with h | h
  · exact n33 u L h1 h h3 h4 hB
  · exact n36 u L h h2 h3 h4 hB

theorem n37 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (75 : ℝ)) (h3 : (3718 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 3718) (k := 12144) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 291917) (k := 18591) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (12144 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (18 : ℝ) (75 : ℝ) (3718 : ℝ) (291917 : ℝ) _ _ ((24970 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (75 : ℝ) (291917 : ℝ) _ 21894402 24970 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n31 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (75 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (3718 : ℝ) with h | h
  · exact n32 u L h1 h2 h3 h hB
  · exact n37 u L h1 h2 h h4 hB

theorem n39 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (3718 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 215) (k := 7934) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 3718) (k := 12145) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (7934 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (75 : ℝ) (316 : ℝ) (215 : ℝ) (3718 : ℝ) _ _ ((20650 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (316 : ℝ) (3718 : ℝ) _ 1176011 20650 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n40 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (3718 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 3718) (k := 12144) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 291917) (k := 18591) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (12144 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (75 : ℝ) (316 : ℝ) (3718 : ℝ) (291917 : ℝ) _ _ ((27095 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (316 : ℝ) (291917 : ℝ) _ 92247122 27095 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n38 (u L : ℝ) (h1 : (75 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (3718 : ℝ) with h | h
  · exact n39 u L h1 h2 h3 h hB
  · exact n40 u L h1 h2 h h4 hB

theorem n30 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (75 : ℝ) with h | h
  · exact n31 u L h1 h h3 h4 hB
  · exact n38 u L h h2 h3 h4 hB

theorem n20 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (215 : ℝ) with h | h
  · exact n21 u L h1 h2 h3 h hB
  · exact n30 u L h1 h2 h h4 hB

theorem n2 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (18 : ℝ) with h | h
  · exact n3 u L h1 h h3 h4 hB
  · exact n20 u L h h2 h3 h4 hB

theorem n45 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (231970347 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 291917) (k := 18590) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 231970347) (k := 28457) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (18590 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (4 : ℝ) (291917 : ℝ) (231970347 : ℝ) _ _ ((30505 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (4 : ℝ) (231970347 : ℝ) _ 927882334 30505 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n46 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (231970347 : ℝ) ≤ L) (h4 : L ≤ (6376759205451 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 231970347) (k := 28456) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 6376759205451) (k := 43557) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (28456 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (4 : ℝ) (231970347 : ℝ) (6376759205451 : ℝ) _ _ ((45605 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (4 : ℝ) (6376759205451 : ℝ) _ 25507036823996 45605 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n44 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (6376759205451 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (231970347 : ℝ) with h | h
  · exact n45 u L h1 h2 h3 h hB
  · exact n46 u L h1 h2 h h4 hB

theorem n47 (u L : ℝ) (h1 : (4 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (6376759205451 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 291917) (k := 18590) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 6376759205451) (k := 43557) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (18590 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (4 : ℝ) (18 : ℝ) (291917 : ℝ) (6376759205451 : ℝ) _ _ ((47827 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (18 : ℝ) (6376759205451 : ℝ) _ 114781665700352 47827 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n43 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (6376759205451 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (4 : ℝ) with h | h
  · exact n44 u L h1 h h3 h4 hB
  · exact n47 u L h h2 h3 h4 hB

theorem n50 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (6376759205451 : ℝ) ≤ L) (h4 : L ≤ (39759304710872203264 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 6376759205451) (k := 43556) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 39759304710872203264) (k := 66671) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (43556 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (4 : ℝ) (6376759205451 : ℝ) (39759304710872203264 : ℝ) _ _ ((68719 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (4 : ℝ) (39759304710872203264 : ℝ) _ 159037218843488818166 68719 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n51 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (39759304710872203264 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 39759304710872203264) (k := 66670) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 1000000000000000000000000000000) (k := 102050) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (66670 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1 : ℝ) (4 : ℝ) (39759304710872203264 : ℝ) (1000000000000000000000000000000 : ℝ) _ _ ((104098 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (4 : ℝ) (1000000000000000000000000000000 : ℝ) _ 4000000000000000000000000011948 104098 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n49 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (4 : ℝ)) (h3 : (6376759205451 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (39759304710872203264 : ℝ) with h | h
  · exact n50 u L h1 h2 h3 h hB
  · exact n51 u L h1 h2 h h4 hB

theorem n52 (u L : ℝ) (h1 : (4 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (6376759205451 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 6376759205451) (k := 43556) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 1000000000000000000000000000000) (k := 102050) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (43556 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (4 : ℝ) (18 : ℝ) (6376759205451 : ℝ) (1000000000000000000000000000000 : ℝ) _ _ ((106320 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (18 : ℝ) (1000000000000000000000000000000 : ℝ) _ 18000000000000000000000000011990 106320 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n48 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (6376759205451 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (4 : ℝ) with h | h
  · exact n49 u L h1 h h3 h4 hB
  · exact n52 u L h h2 h3 h4 hB

theorem n42 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (18 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (6376759205451 : ℝ) with h | h
  · exact n43 u L h1 h2 h3 h hB
  · exact n48 u L h1 h2 h h4 hB

theorem n54 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (6376759205451 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 291917) (k := 18590) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 6376759205451) (k := 43557) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (18590 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (18 : ℝ) (316 : ℝ) (291917 : ℝ) (6376759205451 : ℝ) _ _ ((52060 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (316 : ℝ) (6376759205451 : ℝ) _ 2015055908925644 52060 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n55 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (6376759205451 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 6376759205451) (k := 43556) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 1000000000000000000000000000000) (k := 102050) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (43556 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (18 : ℝ) (316 : ℝ) (6376759205451 : ℝ) (1000000000000000000000000000000 : ℝ) _ _ ((110553 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (316 : ℝ) (1000000000000000000000000000000 : ℝ) _ 316000000000000000000000000012884 110553 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n53 (u L : ℝ) (h1 : (18 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (6376759205451 : ℝ) with h | h
  · exact n54 u L h1 h2 h3 h hB
  · exact n55 u L h1 h2 h h4 hB

theorem n41 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (18 : ℝ) with h | h
  · exact n42 u L h1 h h3 h4 hB
  · exact n53 u L h h2 h3 h4 hB

theorem n1 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (316 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (291917 : ℝ) with h | h
  · exact n2 u L h1 h2 h3 h hB
  · exact n41 u L h1 h2 h h4 hB

theorem n60 (u L : ℝ) (h1 : (316 : ℝ) ≤ u) (h2 : u ≤ (1333 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 9) (k := 3246) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 215) (k := 7935) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (3246 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (316 : ℝ) (1333 : ℝ) (99 / 10 : ℝ) (215 : ℝ) _ _ ((18585 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (1333 : ℝ) (215 : ℝ) _ 290673 18585 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n61 (u L : ℝ) (h1 : (1333 : ℝ) ≤ u) (h2 : u ≤ (5621 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 9) (k := 3246) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 215) (k := 7935) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (3246 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (1333 : ℝ) (5621 : ℝ) (99 / 10 : ℝ) (215 : ℝ) _ _ ((20711 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (5621 : ℝ) (215 : ℝ) _ 1225457 20711 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n59 (u L : ℝ) (h1 : (316 : ℝ) ≤ u) (h2 : u ≤ (5621 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (215 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (1333 : ℝ) with h | h
  · exact n60 u L h1 h h3 h4 hB
  · exact n61 u L h h2 h3 h4 hB

theorem n62 (u L : ℝ) (h1 : (316 : ℝ) ≤ u) (h2 : u ≤ (5621 : ℝ)) (h3 : (215 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 215) (k := 7934) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 291917) (k := 18591) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (7934 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (316 : ℝ) (5621 : ℝ) (215 : ℝ) (291917 : ℝ) _ _ ((31347 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (5621 : ℝ) (291917 : ℝ) _ 1640882722 31347 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n58 (u L : ℝ) (h1 : (316 : ℝ) ≤ u) (h2 : u ≤ (5621 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (215 : ℝ) with h | h
  · exact n59 u L h1 h2 h3 h hB
  · exact n62 u L h1 h2 h h4 hB

theorem n63 (u L : ℝ) (h1 : (5621 : ℝ) ≤ u) (h2 : u ≤ (100000 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 9) (k := 3246) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 291917) (k := 18591) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (3246 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (5621 : ℝ) (100000 : ℝ) (99 / 10 : ℝ) (291917 : ℝ) _ _ ((35600 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (100000 : ℝ) (291917 : ℝ) _ 29192000402 35600 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n57 (u L : ℝ) (h1 : (316 : ℝ) ≤ u) (h2 : u ≤ (100000 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (291917 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (5621 : ℝ) with h | h
  · exact n58 u L h1 h h3 h4 hB
  · exact n63 u L h h2 h3 h4 hB

theorem n64 (u L : ℝ) (h1 : (316 : ℝ) ≤ u) (h2 : u ≤ (100000 : ℝ)) (h3 : (291917 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  have hbl := log_ge_nat (y := L) (X := 291917) (k := 18590) (by push_cast; linarith) (by decide +kernel) (by norm_num)
  have hbh := log_le_nat (y := L) (X := 1000000000000000000000000000000) (k := 102050) (by linarith) (by push_cast; linarith) (by decide +kernel)
  have hbl0 : (0 : ℝ) ≤ (18590 : ℕ) / 1024 * 0.6931471803 := by positivity
  refine cell_of (316 : ℝ) (100000 : ℝ) (291917 : ℝ) (1000000000000000000000000000000 : ℝ) _ _ ((119058 : ℕ) / 1024 * 0.6931471808) (by norm_num) (by norm_num)
    h1 h2 h3 h4 hbl hbl0 hbh (fun hB' => lam_of (100000 : ℝ) (1000000000000000000000000000000 : ℝ) _ 100000000000000000000000000000311936 119058 h2 h4 (by linarith) (by linarith)
      (hbl0.trans hbl) hbh (by norm_num) (by decide +kernel) hB') (Or.inr (by unfold Phi2; norm_num)) hB

theorem n56 (u L : ℝ) (h1 : (316 : ℝ) ≤ u) (h2 : u ≤ (100000 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total L (291917 : ℝ) with h | h
  · exact n57 u L h1 h2 h3 h hB
  · exact n64 u L h1 h2 h h4 hB

theorem n0 (u L : ℝ) (h1 : (1 : ℝ) ≤ u) (h2 : u ≤ (100000 : ℝ)) (h3 : (99 / 10 : ℝ) ≤ L) (h4 : L ≤ (1000000000000000000000000000000 : ℝ)) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u (316 : ℝ) with h | h
  · exact n1 u L h1 h h3 h4 hB
  · exact n56 u L h h2 h3 h4 hB

/-- The boxes cover `1 ≤ u ≤ 10^5`, `9.9 ≤ L ≤ 10^30`. -/
theorem box_all (u L : ℝ) (h1 : 1 ≤ u) (h2 : u ≤ 100000) (h3 : 99 / 10 ≤ L)
    (h4 : L ≤ 1000000000000000000000000000000) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 :=
  n0 u L (by exact_mod_cast h1) (by exact_mod_cast h2) h3 (by exact_mod_cast h4) hB

end LLS.Thm14.Cells

end

section


/-!
# The two-variable condition outside the boxes: `u ≥ 10^5`, or `L ≥ 10^30`

With `a = log u`, `b = log L`: `(log L)² ≤ 4L` and `Bf ≤ 12uL`, so `log Bf ≤ a + b + 2.5`. For
`u ≥ 10^5` the term `0.609u` beats everything (`a² ≤ 16√u`); for `L ≥ 10^30` and `u ≤ 10^5`,
`log Bf ≤ b + 14.1` and `2.5b²` beats `0.86b² + 6.26b + 126`.
-/

namespace LLS.Thm14

open Real

lemma log_sq_le_four {L : ℝ} (hL : 0 ≤ L) : Real.log L ^ 2 ≤ 4 * L ∨ Real.log L < 0 := by
  rcases lt_or_ge (Real.log L) 0 with h | h
  · exact Or.inr h
  · left
    have h1 := Real.log_le_rpow_div hL (show (0 : ℝ) < 1 / 2 by norm_num)
    have e : L ^ (1 / 2 : ℝ) / (1 / 2) = 2 * √L := by rw [← Real.sqrt_eq_rpow]; ring
    rw [e] at h1
    have := Real.sq_sqrt hL
    nlinarith

lemma Bf_le {u L : ℝ} (hu : 1 ≤ u) (hL : 9.9 ≤ L) : Bf u L ≤ 12 * (u * L) := by
  unfold Bf
  have hb := log_sq_le_four (show 0 ≤ L by linarith)
  have hb0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hb2 : Real.log L ^ 2 ≤ 4 * L := hb.resolve_right (by linarith)
  nlinarith

lemma log_Bf_le {u L : ℝ} (hu : 1 ≤ u) (hL : 9.9 ≤ L) :
    Real.log (Bf u L) ≤ Real.log u + Real.log L + 2.5 := by
  have hB0 : 0 < Bf u L := by
    unfold Bf; have := sq_nonneg (Real.log L); nlinarith
  have h12 : Real.log 12 ≤ 2.5 := by
    have := LLS.log_le_of_pow 12 3672 1024 (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at this; linarith
  have := Real.log_le_log hB0 (Bf_le hu hL)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) (by linarith)] at this
  linarith

set_option maxHeartbeats 400000 in
theorem tail_u (u L : ℝ) (hu : 100000 ≤ u) (hL : 9.9 ≤ L) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  set a := Real.log u
  set b := Real.log L
  have hu0 : 0 < u := by linarith
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hb0 : 0 ≤ b := Real.log_nonneg (by linarith)
  have hb2 : b ^ 2 ≤ 4 * L := (log_sq_le_four (by linarith)).resolve_right (by linarith)
  have hlam0 : 0 ≤ Real.log (Bf u L) := Real.log_nonneg (by linarith)
  set T := a + b + 2.5 with hTdef
  have hm := Phi2_mono (u := u) (L := L) (u1 := u) (L1 := L) hu0 le_rfl (by linarith) le_rfl hlam0
    (log_Bf_le (by linarith) hL)
  refine hm.trans ?_
  show Phi2 u L T ≤ 0.609 * u + 1.58 + 5 / 2 * b ^ 2
  unfold Phi2
  have hT2 : T ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 18.75 := by
    rw [hTdef]
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 2.5), sq_nonneg (b - 2.5)]
  have hL3 : (12.9 : ℝ) ≤ L + 3 := by linarith
  -- each fraction
  have hn0 : 0 ≤ 18 * a ^ 2 + 45.86 * a + 248.4 := by positivity
  have f1 : (6 * T ^ 2 + 45.86 * T + 21.25) / (L + 3)
      ≤ (18 * a ^ 2 + 45.86 * a + 248.4) / 12.9 + 72 + 45.86 * b / 12.9 := by
    have hT0 : 0 ≤ T := by positivity
    have s1 : (6 * T ^ 2 + 45.86 * T + 21.25) / (L + 3)
        ≤ ((18 * a ^ 2 + 45.86 * a + 248.4) + 18 * b ^ 2 + 45.86 * b) / (L + 3) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    rw [show ((18 * a ^ 2 + 45.86 * a + 248.4) + 18 * b ^ 2 + 45.86 * b) / (L + 3)
        = (18 * a ^ 2 + 45.86 * a + 248.4) / (L + 3) + 18 * b ^ 2 / (L + 3) + 45.86 * b / (L + 3)
        by ring] at s1
    have s2 : (18 * a ^ 2 + 45.86 * a + 248.4) / (L + 3) ≤ (18 * a ^ 2 + 45.86 * a + 248.4) / 12.9 :=
      div_le_div_of_nonneg_left hn0 (by norm_num) hL3
    have s3 : 18 * b ^ 2 / (L + 3) ≤ 72 := by rw [div_le_iff₀ (by linarith)]; linarith
    have s4 : 45.86 * b / (L + 3) ≤ 45.86 * b / 12.9 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hL3
    linarith
  have f2 : (20 * T ^ 2 + 18.0008 * T + 3) / 31622
      ≤ (60 * a ^ 2 + 60 * b ^ 2 + 375 + 18.0008 * T + 3) / 31622 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have f3 : 0.58824 * T ^ 2 / u ≤ 0.58824 * (3 * a ^ 2 + 3 * b ^ 2 + 18.75) / 100000 :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) hu
  -- `a` against `u`
  have hq : (u ^ (1 / 4 : ℝ)) ^ 2 = √u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, Real.sqrt_eq_rpow]; norm_num
  have ha1 : a ≤ 4 * u ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [div_eq_mul_inv] at this; norm_num at this ⊢; linarith
  have hr0 : 0 ≤ u ^ (1 / 4 : ℝ) := by positivity
  have hsq : √u * √u = u := Real.mul_self_sqrt hu0.le
  have h316 : (316 : ℝ) ≤ √u := by
    rw [show (316 : ℝ) = √(316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr1 : u ^ (1 / 4 : ℝ) ≤ √u := by
    have : (1 : ℝ) ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have ha2 : a ^ 2 ≤ 16 * √u := by rw [← hq]; nlinarith
  have hb : 2.4 * b ^ 2 - 9.82 * b ≥ -10.1 := by nlinarith [sq_nonneg (b - 2.05)]
  have h316' : 316 * √u ≤ u := by nlinarith
  have ha3 : a ≤ 4 * √u := by linarith
  have k1 : 1.3973 * a ^ 2 + 9.81 * a ≤ 61.61 * √u := by linarith
  have k2 : 2.498 * b ^ 2 - 9.81 * b ≥ -10.1 := by nlinarith [sq_nonneg b]
  have k3 : 61.61 * √u + 118 ≤ 0.609 * u := by linarith
  have e1 : (18 * a ^ 2 + 45.86 * a + 248.4) / 12.9 = 18 / 12.9 * a ^ 2 + 45.86 / 12.9 * a + 248.4 / 12.9 := by ring
  have e2 : (60 * a ^ 2 + 60 * b ^ 2 + 375 + 18.0008 * T + 3) / 31622
      = 60 / 31622 * a ^ 2 + 60 / 31622 * b ^ 2 + 378 / 31622 + 18.0008 / 31622 * T := by ring
  have e3 : 0.58824 * (3 * a ^ 2 + 3 * b ^ 2 + 18.75) / 100000
      = 0.58824 * 3 / 100000 * a ^ 2 + 0.58824 * 3 / 100000 * b ^ 2 + 0.58824 * 18.75 / 100000 := by ring
  rw [e1] at f1
  rw [e2] at f2
  rw [e3] at f3
  norm_num at f1 f2 f3 k1 k2 k3 ⊢
  linarith

theorem tail_L (u L : ℝ) (hu1 : 1 ≤ u) (hu : u ≤ 100000) (hL : 10 ^ 30 ≤ L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  set b := Real.log L
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L := by linarith
  have hb69 : 69 ≤ b := by
    have := log_ge_nat (y := L) (X := 10 ^ 30) (k := 102049) (by push_cast; linarith)
      (by decide +kernel) (by norm_num)
    linarith
  have hb2 : b ^ 2 ≤ 4 * L := (log_sq_le_four hL0.le).resolve_right (by linarith)
  have hlogu : Real.log u ≤ 11.6 := by
    have := log_le_nat (y := u) (X := 100000) (k := 17009) hu0 (by push_cast; linarith)
      (by decide +kernel)
    linarith
  have hlam0 : 0 ≤ Real.log (Bf u L) := by
    refine Real.log_nonneg ?_
    unfold Bf; have := sq_nonneg b; nlinarith
  have hlam : Real.log (Bf u L) ≤ b + 14.1 := by
    have := log_Bf_le hu1 (by linarith : (9.9 : ℝ) ≤ L); linarith
  have hm := Phi2_mono (u := u) (L := L) (u1 := 1) (L1 := L) one_pos hu1 hL0 le_rfl hlam0 hlam
  refine hm.trans ?_
  unfold Phi2
  have hT2 : (b + 14.1) ^ 2 ≤ 1.46 * b ^ 2 := by nlinarith
  have hbL : b ≤ 0.06 * L := by nlinarith
  have f1 : (6 * (b + 14.1) ^ 2 + 45.86 * (b + 14.1) + 21.25) / (L + 3) ≤ 37 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hu0' : 0 ≤ u := hu0.le
  nlinarith

end LLS.Thm14

end

section



/-!
# The condition `(★)` of `LLS.Thm14.reduce`, in both ranges of `Bf`

* `LLS.Thm14.star_small`: `Bf < 31622`, `s = 31622`. Then `(★)` is
  `31622 − uL > 68.30 + 2.4271u + 0.002L`, which follows from `uL + 3u + 6 + 2.5(log L)² < 31622`
  after splitting at `L = 128, 1000, 4000`.
* `LLS.Thm14.star_large`: `Bf ≥ 31622`, `Bf − 1 < s ≤ Bf`. With `λ = log Bf ≥ ½ log s²`,
  `(★)` follows from `Phi2 u L λ ≤ 0.609u + 1.58 + 2.5(log L)²`, which is
  `LLS.Thm14.Cells.box_all` for `u ≤ 10^5`, `L ≤ 10^30`, and `LLS.Thm14.tail_u`,
  `LLS.Thm14.tail_L` beyond.
-/

namespace LLS.Thm14

open Real

theorem phi2_all (u L : ℝ) (hu : 1 ≤ u) (hL : 9.9 ≤ L) (hB : 31622 ≤ Bf u L) :
    Phi2 u L (Real.log (Bf u L)) ≤ 0.609 * u + 1.58 + 5 / 2 * Real.log L ^ 2 := by
  rcases le_total u 100000 with h | h
  · rcases le_total L (10 ^ 30) with h' | h'
    · exact Cells.box_all u L hu h (by linarith) (by norm_num at h' ⊢; linarith) hB
    · exact tail_L u L hu h h'
  · exact tail_u u L h hL hB

lemma logs31622 : 20.72 ≤ Real.log (((31622 : ℕ) ^ 2 : ℕ) : ℝ) ∧
    Real.log (((31622 : ℕ) ^ 2 : ℕ) : ℝ) ≤ 20.7238 := by
  refine ⟨logX_ge le_rfl, ?_⟩
  have := log_le_nat (y := (((31622 : ℕ) ^ 2 : ℕ) : ℝ)) (X := 999950884) (k := 30615)
    (by norm_num) (by norm_num) (by decide +kernel)
  linarith

theorem star_small (u L : ℝ) (hu : 1 ≤ u) (hL : 9.9 ≤ L) (hB : Bf u L < 31622) :
    ((31622 : ℕ) : ℝ) * 3.42 + 2.391 * u * (31622 : ℕ)
        + 3.127 * Real.log ((((31622 : ℕ) ^ 2 : ℕ)) : ℝ) * (31622 : ℕ)
        + u * (1.5 * Real.log ((((31622 : ℕ) ^ 2 : ℕ)) : ℝ) ^ 2
          + 22.93 * Real.log ((((31622 : ℕ) ^ 2 : ℕ)) : ℝ) + 21.25)
        + 5 * Real.log ((((31622 : ℕ) ^ 2 : ℕ)) : ℝ) ^ 2
        + 9.0004 * Real.log ((((31622 : ℕ) ^ 2 : ℕ)) : ℝ) + 3
        + 0.14706 * Real.log ((((31622 : ℕ) ^ 2 : ℕ)) : ℝ) ^ 2 * L
      < ((31622 : ℕ) : ℝ) * (((31622 : ℕ) : ℝ) - u * L) := by
  obtain ⟨hl1, hl2⟩ := logs31622
  set l := Real.log ((((31622 : ℕ) ^ 2 : ℕ)) : ℝ)
  set b := Real.log L
  have hb0 : 0 ≤ b := Real.log_nonneg (by linarith)
  have hl0 : 0 ≤ l := by linarith
  have hlsq : l ^ 2 ≤ 429.48 := by nlinarith
  have hu0 : 0 ≤ u := by linarith
  have hL0 : 0 ≤ L := by linarith
  have k1 : u * (1.5 * l ^ 2 + 22.93 * l + 21.25) ≤ u * 1140.7 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hu0
  have k2 : 0.14706 * l ^ 2 * L ≤ 63.17 * L := by nlinarith
  have k3 : 3.127 * l ≤ 64.81 := by linarith
  have hBu : u * L + 3 * u + 6 + 2.5 * b ^ 2 < 31622 := by unfold Bf at hB; linarith
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have huL : u * L ≤ 31616 := by linarith
  -- the reduced inequality `31553.7 − uL − 2.4271u − 0.002L > 0`
  have key : u * L + 2.4271 * u + 0.002 * L < 31553.7 := by
    rcases le_total 4000 L with h4 | h4
    · have hb := log_ge_nat (y := L) (X := 4000) (k := 12252) (by push_cast; linarith)
        (by decide +kernel) (by norm_num)
      have : 8.29 ≤ b := by linarith
      have : 171.8 ≤ 2.5 * b ^ 2 := by nlinarith
      have : L ≤ 31616 := by nlinarith
      linarith
    rcases le_total 1000 L with h3 | h3
    · have hb := log_ge_nat (y := L) (X := 1000) (k := 10204) (by push_cast; linarith)
        (by decide +kernel) (by norm_num)
      have : 6.9 ≤ b := by linarith
      have : 119 ≤ 2.5 * b ^ 2 := by nlinarith
      linarith
    rcases le_total 128 L with h2 | h2
    · have hb := log_ge_nat (y := L) (X := 128) (k := 7168) (by push_cast; linarith)
        (by decide +kernel) (by norm_num)
      have : 4.85 ≤ b := by linarith
      have : 58.8 ≤ 2.5 * b ^ 2 := by nlinarith
      rcases le_total u 10 with hu10 | hu10
      · have : u * L ≤ 10 * 1000 := mul_le_mul hu10 h3 hL0 (by norm_num)
        linarith
      · linarith
    · rcases le_total u 110 with hu1 | hu1
      · have : u * L ≤ 110 * 128 := mul_le_mul hu1 h2 hL0 (by norm_num)
        linarith
      · linarith
  push_cast
  nlinarith

theorem star_large (u L : ℝ) (s : ℕ) (hu : 1 ≤ u) (hL : 9.9 ≤ L) (hB : 31622 ≤ Bf u L)
    (hs1 : Bf u L - 1 < s) (hs2 : (s : ℝ) ≤ Bf u L) :
    (s : ℝ) * 3.42 + 2.391 * u * s + 3.127 * Real.log ((s ^ 2 : ℕ) : ℝ) * s
        + u * (1.5 * Real.log ((s ^ 2 : ℕ) : ℝ) ^ 2 + 22.93 * Real.log ((s ^ 2 : ℕ) : ℝ) + 21.25)
        + 5 * Real.log ((s ^ 2 : ℕ) : ℝ) ^ 2 + 9.0004 * Real.log ((s ^ 2 : ℕ) : ℝ) + 3
        + 0.14706 * Real.log ((s ^ 2 : ℕ) : ℝ) ^ 2 * L < (s : ℝ) * ((s : ℝ) - u * L) := by
  have hcell := phi2_all u L hu hL hB
  set lam := Real.log (Bf u L)
  set S : ℝ := (s : ℝ)
  set b := Real.log L
  have hS : 31621 < S := by linarith
  have hS0 : 0 < S := by linarith
  have hSn : 31621 < s := by
    by_contra h
    have : (s : ℝ) ≤ 31621 := by exact_mod_cast (not_lt.1 h)
    linarith
  have hS2 : (31622 : ℝ) ≤ S := by
    have : (31622 : ℕ) ≤ s := hSn
    have h : ((31622 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.2 this
    calc (31622 : ℝ) = ((31622 : ℕ) : ℝ) := by norm_num
      _ ≤ S := h
  have hb0 : 0 ≤ b := Real.log_nonneg (by linarith)
  have hu0 : 0 < u := by linarith
  have hL3 : 0 < L + 3 := by linarith
  -- `l = log s² ≤ 2λ`
  have hl : Real.log ((s ^ 2 : ℕ) : ℝ) ≤ 2 * lam := by
    have e : Real.log ((s ^ 2 : ℕ) : ℝ) = 2 * Real.log S := by
      rw [show ((s ^ 2 : ℕ) : ℝ) = S ^ 2 by push_cast; rfl, Real.log_pow]; norm_num
    rw [e]
    have := Real.log_le_log hS0 hs2
    linarith
  have hl0 : 0 ≤ Real.log ((s ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  set l := Real.log ((s ^ 2 : ℕ) : ℝ)
  have hlam0 : 0 ≤ lam := by linarith
  have hl2 : l ^ 2 ≤ 4 * lam ^ 2 := by nlinarith
  -- `D = S − uL > 3u + 5 + 2.5 b²`
  have hD : 3 * u + 5 + 5 / 2 * b ^ 2 < S - u * L := by unfold Bf at hs1; linarith
  have huL3 : u * (L + 3) ≤ S := by nlinarith
  have huL : u * L ≤ S := by nlinarith
  -- the three transfers
  set P := 6 * lam ^ 2 + 45.86 * lam + 21.25 with hPdef
  set Q := 20 * lam ^ 2 + 18.0008 * lam + 3 with hQdef
  have tP : u * (1.5 * l ^ 2 + 22.93 * l + 21.25) ≤ S * (P / (L + 3)) := by
    have h1 : u * (1.5 * l ^ 2 + 22.93 * l + 21.25) ≤ u * P :=
      mul_le_mul_of_nonneg_left (by rw [hPdef]; nlinarith) hu0.le
    have h2 : u * P = u * (L + 3) * (P / (L + 3)) := by field_simp
    have hP0 : 0 ≤ P / (L + 3) := div_nonneg (by positivity) hL3.le
    have h3 := mul_le_mul_of_nonneg_right huL3 hP0
    linarith
  have tQ : 5 * l ^ 2 + 9.0004 * l + 3 ≤ S * (Q / 31622) := by
    have h1 : 5 * l ^ 2 + 9.0004 * l + 3 ≤ Q := by rw [hQdef]; nlinarith
    have hQ0 : 0 ≤ Q / 31622 := div_nonneg (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hS2 hQ0
    have h3 : (31622 : ℝ) * (Q / 31622) = Q := by field_simp
    linarith
  have tR : 0.14706 * l ^ 2 * L ≤ S * (0.58824 * lam ^ 2 / u) := by
    have h1 : 0.14706 * l ^ 2 * L ≤ 0.58824 * lam ^ 2 * L := by nlinarith
    have h2 : 0.58824 * lam ^ 2 * L = u * L * (0.58824 * lam ^ 2 / u) := by field_simp
    have h0 : 0 ≤ 0.58824 * lam ^ 2 / u := div_nonneg (by positivity) hu0.le
    have h3 := mul_le_mul_of_nonneg_right huL h0
    linarith
  have tl : 3.127 * l * S ≤ 6.254 * lam * S := by nlinarith
  have hcS := mul_le_mul_of_nonneg_left hcell hS0.le
  have hsum : S * Phi2 u L lam = S * (6.254 * lam) + S * (P / (L + 3)) + S * (Q / 31622)
      + S * (0.58824 * lam ^ 2 / u) := by unfold Phi2; ring
  have hDS := mul_lt_mul_of_pos_left hD hS0
  nlinarith

end LLS.Thm14

end

section



/-!
# Target statements (fixed once written; do not edit to make a proof go through)

Source: Y. Lamzouri, X. Li, K. Soundararajan, *Conditional bounds for the least quadratic
non-residue and related problems*, Math. Comp. 84 (2015), 2391–2412, arXiv:1309.3595 (the
statements below are read from the corrected arXiv source `QuaResL1Corrected.tex`, v3, 2016).
All results there assume GRH for Dirichlet `L`-functions; in Lean that hypothesis is
`Erdos985.DirichletLNonvanishingRightOfHalf`, copied word for word in erdos-985 from
leanprover-community/riemann-hypothesis `src/Statements.lean`, and it is never restated here.

The definitions are the paper's statements, transcribed literally:

* `LLS.A`, `LLS.B`, `LLS.LeastPrimeOutsideSubgroup`: Theorem 1.1 (1).
* `LLS.LeastPrimeOutsideSubgroupRough`: Theorem 1.1 (2).
* `LLS.LeastNonresidueBelowLogSq`: Corollary 1.2.
* `LLS.LeastPrimeInCoset`: Theorem 1.4.
* `LLS.L1UpperBound`, `LLS.L1LowerBound`: Theorem 1.5.

Conventions. `ω(q)` is `q.primeFactors.card`; `Σ_{p | q}` is a sum over `q.primeFactors`;
`L(1, χ)` is Mathlib's `DirichletCharacter.LFunction χ 1`; `γ` is `Real.eulerMascheroniConstant`.
"`ℓ` lies in `H`" for a prime `ℓ ∤ q` means that its unit `ZMod.unitOfCoprime ℓ _` lies in `H`.
-/

namespace LLS

open Real






/-- **LLS Theorem 1.4**. For `q ≥ 20000`, a subgroup `H` of `(ℤ/qℤ)ˣ` of index `h > 1` and a
coset `aH`, the least prime `p` in `aH` satisfies `p ≤ 10⁹` or
`p ≤ ((h − 1) log q + 3(h + 1) + (5/2)(log log q)²)²`. -/
def LeastPrimeInCoset : Prop :=
  ∀ q : ℕ, 20000 ≤ q → ∀ H : Subgroup (ZMod q)ˣ, 1 < H.index → ∀ a : (ZMod q)ˣ,
    ∃ p : ℕ, p.Prime ∧ ∃ hp : p.Coprime q, a⁻¹ * ZMod.unitOfCoprime p hp ∈ H ∧
      ((p : ℝ) ≤ 10 ^ 9 ∨
        (p : ℝ) ≤ ((H.index - 1 : ℝ) * log q + 3 * (H.index + 1 : ℝ)
          + 5 / 2 * log (log q) ^ 2) ^ 2)



end LLS

end

section



/-!
# LLS Theorem 1.4 under GRH, with the paper's bound

For `q ≥ 20000`, a subgroup `H` of index `h > 1` and a coset `aH`, let
`B = (h − 1) log q + 3(h + 1) + (5/2)(log log q)²`, `s = max(31622, ⌊B⌋)` and `X = s²`. If no
prime `p ≤ X` lay in `aH`, `LLS.Thm14.main_ineq` (orthogonality over the characters trivial on
`H`, the explicit formulas for each of them, and the square-prime-power bound) and
`LLS.Thm14.reduce` with `LLS.Thm14.star_small` / `LLS.Thm14.star_large` contradict each other.
Since `X ≤ 31622² < 10⁹` or `X ≤ B²`, the least prime in `aH` is `≤ 10⁹` or `≤ B²`. No finite
computation over `q` or `h` is needed.
-/

namespace LLS.Thm14

open Real Finset

/-- `ω(q) ≤ 10 + log q / log 30`: at most ten prime factors below `30`, the rest are `≥ 30`. -/
lemma omega_le (q : ℕ) (hq : q ≠ 0) :
    (q.primeFactors.card : ℝ) ≤ 10 + Real.log q / Real.log 30 := by
  classical
  set S1 := q.primeFactors.filter (· < 30)
  set S2 := q.primeFactors.filter (fun p => ¬ p < 30)
  have hsplit : q.primeFactors.card = S1.card + S2.card :=
    (card_filter_add_card_filter_not _).symm
  have h1 : S1.card ≤ 10 := by
    have : S1 ⊆ (range 30).filter Nat.Prime := fun p hp => by
      simp only [S1, mem_filter, Nat.mem_primeFactors] at hp
      simp only [mem_filter, mem_range]
      exact ⟨hp.2, hp.1.1⟩
    exact (card_le_card this).trans (by decide)
  have h2 : 30 ^ S2.card ≤ q := by
    have hp : 30 ^ S2.card ≤ ∏ p ∈ S2, p :=
      Finset.pow_card_le_prod _ _ _ fun p hp => not_lt.1 (mem_filter.1 hp).2
    have hd : ∏ p ∈ S2, p ∣ q :=
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q)
    exact hp.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)
  have hlog30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
  have h2' : (S2.card : ℝ) * Real.log 30 ≤ Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
  have : (S2.card : ℝ) ≤ Real.log q / Real.log 30 := by rw [le_div_iff₀ hlog30]; exact h2'
  rw [hsplit]; push_cast
  have : (S1.card : ℝ) ≤ 10 := by exact_mod_cast h1
  linarith

lemma llp_le_two (s : ℕ) (hs : 31622 ≤ s) (p : ℕ) (hp : p.Prime) :
    llp (s ^ 2) p ≤ (Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 2 / 2) ^ 2 / 2 := by
  have hl := logX_ge hs
  have hX : 1 ≤ s ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases lt_or_ge (s ^ 2) p with h | h
  · rw [llp_eq_zero hp h]; positivity
  · refine (llp_le _ p hp hX).trans ?_
    have h2p : Real.log 2 ≤ Real.log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
    have hpX : Real.log p ≤ Real.log ((s ^ 2 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
    have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log p / 2 := by linarith
    have : Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log p / 2
        ≤ Real.log ((s ^ 2 : ℕ) : ℝ) - Real.log 2 / 2 := by linarith
    have := pow_le_pow_left₀ (by linarith) this 2
    linarith

lemma psiU_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ psiU y := by
  unfold psiU
  have := Real.log_nonneg hy
  positivity

lemma Pc_nonneg {L S l : ℝ} (hS : 31622 ≤ S) (hL : 9.9 ≤ L) (hl : 0 ≤ l) : 0 ≤ Pc L S l := by
  unfold Pc
  obtain ⟨hA1, -⟩ := Acoef_bounds hS
  have hsq : 1 / S ^ 2 ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsq0 : 0 ≤ 1 / S ^ 2 := by positivity
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hin : 0 ≤ (1 - 1 / S ^ 2) * L - 1.72 + Real.log 2 * (1 + 1 / S ^ 2)
      + Real.log 3 / S ^ 2 := by
    have : 9.8 ≤ (1 - 1 / S ^ 2) * L := by nlinarith
    have : 0 ≤ Real.log 2 * (1 + 1 / S ^ 2) := by positivity
    have : 0 ≤ Real.log 3 / S ^ 2 := by positivity
    linarith
  have hmax : 0 ≤ max (L - 3) (l + 2) := le_max_of_le_right (by linarith)
  have := mul_nonneg (show 0 ≤ Acoef S by linarith) hin
  have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hl) hmax
  have : 0 ≤ (0.627 * L + 5.93) * l := mul_nonneg (by linarith) hl
  positivity

/-- **LLS Theorem 1.4 under GRH.** -/
theorem leastPrimeInCoset_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    LeastPrimeInCoset := by
  intro q hq H hH a
  have : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := by omega
  set L := Real.log q with hLdef
  have hL : 9.9 ≤ L := by
    have := log_ge_nat (y := (q : ℝ)) (X := 20000) (k := 14630) (by exact_mod_cast hq)
      (by decide +kernel) (by norm_num)
    linarith
  set u := H.index - 1 with hudef
  have hu : 1 ≤ u := by omega
  have hucast : (u : ℝ) = (H.index : ℝ) - 1 := by
    rw [hudef, Nat.cast_sub (by omega)]; simp
  set B := Bf u L with hBdef
  have hBeq : B = ((H.index - 1 : ℝ) * Real.log q + 3 * (H.index + 1 : ℝ)
      + 5 / 2 * Real.log (Real.log q) ^ 2) := by
    rw [hBdef]; unfold Bf; rw [hucast]; ring
  have hB0 : 0 ≤ B := by
    unfold B Bf; have := sq_nonneg (Real.log L)
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = max 31622 ⌊B⌋₊ := ⟨_, rfl⟩
  have hs : 31622 ≤ s := hsdef ▸ le_max_left _ _
  have hsR : (31622 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨N, hNdef⟩ : ∃ N, N = s * 7072 / 10000 + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hNdef]; exact Nat.le_add_left 1 _
  obtain ⟨d, hd⟩ : ∃ d, d = s * 7072 / 10000 := ⟨_, rfl⟩
  have hd1 : d * 10000 ≤ s * 7072 := hd ▸ Nat.div_mul_le_self (s * 7072) 10000
  have hd2 : s * 7072 < (d + 1) * 10000 := by
    rw [hd, Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (by norm_num)
  have hNd : N = d + 1 := by rw [hNdef, hd]
  have hN' : 10000 * N ≤ 7072 * s + 10000 := by rw [hNd]; linarith
  have hN : s ^ 2 ≤ 2 * N ^ 2 := by
    rw [hNd]
    have h7 : 7072 * s ≤ 10000 * (d + 1) := by linarith
    have : (7072 * s) ^ 2 ≤ (10000 * (d + 1)) ^ 2 := Nat.pow_le_pow_left h7 2
    nlinarith
  by_contra hcon
  have hno : ∀ p ≤ s ^ 2, p.Prime → ∀ hp : p.Coprime q, a⁻¹ * ZMod.unitOfCoprime p hp ∉ H := by
    intro p hps hpr hc hmem
    apply hcon
    refine ⟨p, hpr, hc, hmem, ?_⟩
    rcases le_total ⌊B⌋₊ 31622 with h | h
    · left
      have : s = 31622 := by rw [hsdef]; exact max_eq_left h
      have : p ≤ 10 ^ 9 := by rw [this] at hps; omega
      exact_mod_cast this
    · right
      have hse : s = ⌊B⌋₊ := by rw [hsdef]; exact max_eq_right h
      have hsB : (s : ℝ) ≤ B := by rw [hse]; exact Nat.floor_le hB0
      have : (p : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hps
      rw [← hBeq]
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have : (s : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hs0 hsB 2
      linarith
  have hmain := main_ineq hGRH H a s N hs hN hno
  -- the pieces
  set l := Real.log ((s ^ 2 : ℕ) : ℝ)
  have hl := logX_ge hs
  have hllp : ∑ p ∈ q.primeFactors, llp (s ^ 2) p
      ≤ (q.primeFactors.card : ℝ) * ((l - Real.log 2 / 2) ^ 2 / 2) := by
    rw [← nsmul_eq_mul]
    refine (sum_le_sum fun p hp => llp_le_two s hs p (Nat.prime_of_mem_primeFactors hp)).trans ?_
    rw [sum_const]
  have hω := omega_le q hq0
  rw [← hLdef] at hω
  have hP2 := LLS.Sharp.P2sum_le_sharp (LLS.psi1NatBound_of_GRH hGRH) (s ^ 2) (by nlinarith)
  have hm : ((Htil H).card : ℝ) ≤ u + 1 := by
    have := card_Htil_le H
    rw [hucast]; push_cast
    have : ((Htil H).card : ℝ) ≤ H.index := by exact_mod_cast this
    linarith
  have hm1 : (1 : ℝ) ≤ (Htil H).card := by exact_mod_cast card_pos.2 ⟨1, one_mem_Htil H⟩
  have hT0 : 0 ≤ 2 * psiU s + 2 * psiU N := by
    have := psiU_nonneg (y := (s : ℝ)) (by linarith)
    have := psiU_nonneg (y := (N : ℝ)) (by exact_mod_cast hN1)
    linarith
  have hPc0 : 0 ≤ Pc L s l := Pc_nonneg hsR hL (by linarith)
  have hk1 := mul_le_mul_of_nonneg_right hm hT0
  have hk2 := mul_le_mul_of_nonneg_right (show ((Htil H).card : ℝ) - 1 ≤ u by linarith) hPc0
  obtain ⟨hA1, -⟩ := Acoef_bounds hsR
  have hk3 := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ 2 * Acoef s by linarith)
  -- `uL ≤ s` and `(★)`
  have hBu : (u : ℝ) * L + 6 ≤ B := by
    unfold B Bf; have := sq_nonneg (Real.log L)
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    nlinarith
  have hfl := Nat.lt_floor_add_one B
  rcases lt_or_ge B 31622 with hBs | hBs
  · have hfB : ⌊B⌋₊ ≤ 31622 := by
      have : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB0
      have : (⌊B⌋₊ : ℝ) < 31622 := by linarith
      exact_mod_cast this.le
    have hs31 : s = 31622 := by rw [hsdef]; exact max_eq_left hfB
    have huL : (u : ℝ) * L ≤ s := by rw [hs31]; push_cast; linarith
    have hstar := star_small u L (by exact_mod_cast hu) hL hBs
    rw [← hs31] at hstar
    have hred := reduce s N u hs hN' hN1 hu L hL huL _ hω hstar
    linarith
  · have hfB : 31622 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hBs)
    have hse : s = ⌊B⌋₊ := by rw [hsdef]; exact max_eq_right hfB
    have hsB : (s : ℝ) ≤ B := by rw [hse]; exact Nat.floor_le hB0
    have hsB1 : B - 1 < s := by rw [hse]; linarith
    have huL : (u : ℝ) * L ≤ s := by linarith
    have hstar := star_large u L s (by exact_mod_cast hu) hL hBs hsB1 hsB
    have hred := reduce s N u hs hN' hN1 hu L hL huL _ hω hstar
    linarith

end LLS.Thm14

end













namespace LeastPrimeTransfer
private theorem prod_ratio (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, p) ≤ (S.card+1) * ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on_max with
  | empty => decide
  | insert a S hm ih =>
    have h₁ := hS a (Finset.mem_insert_self a S)
    have h₂ : ∀ p ∈ S, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ha : a ∉ S := fun h => (lt_irrefl a) (hm a h)
    have hc := Finset.card_le_card (show S ⊆ Finset.Ico 2 a from
      fun p hp => Finset.mem_Ico.mpr ⟨h₂ p hp,hm p hp⟩)
    rw [Nat.card_Ico] at hc
    have hstep : a*(S.card+1) ≤ (S.card+1+1)*(a-1) := by
      obtain ⟨k,hk⟩ : ∃ k, a = k+2 := ⟨a-2,by omega⟩
      rw [hk, show k+2-1=k+1 by omega]
      nlinarith [show S.card ≤ k by omega]
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
    calc a * (∏ p ∈ S, p) ≤ a*((S.card+1)*∏ p ∈ S, (p-1)) := Nat.mul_le_mul_left _ (ih h₂)
         _ = (a*(S.card+1))*(∏ p ∈ S, (p-1)) := by ring
         _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏ p ∈ S, (p-1)) hstep


private theorem fac_lower (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    S.card.factorial ≤ ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on_max with
  | empty => decide
  | insert a S hm ih =>
    have h₁ := hS a (Finset.mem_insert_self a S)
    have h₂ : ∀ p ∈ S, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ha : a ∉ S := fun h => (lt_irrefl a) (hm a h)
    have hc := Finset.card_le_card (show S ⊆ Finset.Ico 2 a from
      fun p hp => Finset.mem_Ico.mpr ⟨h₂ p hp,hm p hp⟩)
    rw [Nat.card_Ico] at hc
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih h₂)

private theorem phi_lower (q : ℕ) (h : 20000 ≤ q) : 2500 ≤ q.totient := by
  have hp : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hm => (Nat.prime_of_mem_primeFactors hm).two_le
  have e := Nat.totient_mul_prod_primeFactors q
  have hin := Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
  by_cases h7 : q.primeFactors.card ≤ 7
  · have hprod := Nat.mul_le_mul_left q.totient (prod_ratio _ hp)
    rw [e, ← Nat.mul_assoc] at hprod
    have hden : 0 < ∏ p ∈ q.primeFactors, (p-1) := Finset.prod_pos (fun p hm => by have := hp p hm; omega)
    have hq := Nat.le_of_mul_le_mul_right hprod hden
    have := Nat.mul_le_mul_left q.totient (by omega : q.primeFactors.card+1 ≤ 8)
    omega
  · have hu := Nat.mul_le_mul_left q.totient hin
    rw [e, Nat.mul_comm q.totient q] at hu
    have hx := Nat.le_of_mul_le_mul_left hu (by omega : 0 < q)
    have h8 := Nat.factorial_le (by omega : 8 ≤ q.primeFactors.card)
    exact (by decide : 2500 ≤ Nat.factorial 8) |>.trans (h8.trans ((fac_lower _ hp).trans hx))

end LeastPrimeTransfer

namespace LinnikTail

open Real

private theorem bound {F L p : ℝ} (hF : 2500 ≤ F) (hL : 125 ≤ L)
    (hp : p ≤ 10^9 ∨ p ≤ ((F-1)*L + 3*(F+1) + 5/2*(log L)^2)^2) :
    p ≤ (441/400)*(F*L)^2 := by
  have hFL : 2500 * (125 : ℝ) ≤ F * L := mul_le_mul hF hL (by norm_num) (by linarith)
  rcases hp with hp | hp
  · have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2500 * 125)
        (by linarith : 0 ≤ F * L)).2 hFL
    nlinarith only [hp, hsq]
  · have hLp : 0 < L := by linarith
    have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hLp)
    rw [Real.log_sqrt hLp.le] at hs
    have hlp := Real.log_nonneg (by linarith : 1 ≤ L)
    have hsq := (sq_le_sq₀ hlp (by positivity : 0 ≤ 2 * √L)).2 (by linarith : log L ≤ 2 * √L)
    have hsq' : (log L)^2 ≤ 4 * L := by nlinarith [Real.sq_sqrt hLp.le]
    have hA : 3 * (F + 1) ≤ F * L / 40 := by
      nlinarith only [hF, mul_nonneg (show 0 ≤ F by linarith) (show 0 ≤ L - 125 by linarith)]
    have hB : 10 * L ≤ F * L / 40 := by
      nlinarith only [mul_nonneg (show 0 ≤ F - 2500 by linarith) hLp.le, hLp]
    have ht : (F-1)*L + 3*(F+1) + 5/2*(log L)^2 ≤ (21/20)*(F*L) := by
      nlinarith only [hsq', hA, hB, hLp]
    have ha : 0 ≤ (F-1)*L + 3*(F+1) + 5/2*(log L)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ F - 1 by linarith) hLp.le, sq_nonneg (log L)]
    exact hp.trans (by
      have hsq'' := (sq_le_sq₀ ha (by nlinarith : 0 ≤ (21/20)*(F*L))).2 ht
      nlinarith only [hsq''])

end LinnikTail

namespace SharpBounds

theorem target_bound : LinnikZFDirCInf (441/400) := by
  intro h
  have hgrh : Erdos985.DirichletLNonvanishingRightOfHalf := by
    intro n _ χ s hs hne
    by_cases h1 : 1 ≤ s.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hne h1
    · intro hz
      have he := h.2 n χ s hz (by linarith) (lt_of_not_ge h1)
      linarith
  refine ⟨2^200, by norm_num, ?_⟩
  intro q a hq ha
  have hq20 : 20000 ≤ q := (by norm_num : 20000 ≤ (2 : ℕ)^200).trans hq
  letI : NeZero q := ⟨by omega⟩
  have hi : (⊥ : Subgroup (ZMod q)ˣ).index = q.totient := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hphi := LeastPrimeTransfer.phi_lower q hq20
  obtain ⟨p, hp, hpq, hu, hb⟩ :=
    LLS.Thm14.leastPrimeInCoset_of_GRH hgrh q hq20 ⊥ (by rw [hi]; omega) (ZMod.unitOfCoprime a ha)
  rw [hi] at hb
  change (ZMod.unitOfCoprime a ha)⁻¹ * ZMod.unitOfCoprime p hpq = 1 at hu
  have he := inv_mul_eq_one.mp hu
  have hm : p ≡ a [MOD q] := (ZMod.natCast_eq_natCast_iff p a q).mp
    (congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) he.symm)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2^200)
    (by exact_mod_cast hq : (2 : ℝ)^200 ≤ q)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact ⟨p,hp,hm,LinnikTail.bound (by exact_mod_cast LeastPrimeTransfer.phi_lower q hq20)
    (by linarith [Real.log_two_gt_d9]) hb⟩

end SharpBounds

#print axioms SharpBounds.target_bound

/-
                    GNU GENERAL PUBLIC LICENSE
                       Version 3, 29 June 2007

 Copyright (C) 2007 Free Software Foundation, Inc. <https://fsf.org/>
 Everyone is permitted to copy and distribute verbatim copies
 of this license document, but changing it is not allowed.

                            Preamble

  The GNU General Public License is a free, copyleft license for
software and other kinds of works.

  The licenses for most software and other practical works are designed
to take away your freedom to share and change the works.  By contrast,
the GNU General Public License is intended to guarantee your freedom to
share and change all versions of a program--to make sure it remains free
software for all its users.  We, the Free Software Foundation, use the
GNU General Public License for most of our software; it applies also to
any other work released this way by its authors.  You can apply it to
your programs, too.

  When we speak of free software, we are referring to freedom, not
price.  Our General Public Licenses are designed to make sure that you
have the freedom to distribute copies of free software (and charge for
them if you wish), that you receive source code or can get it if you
want it, that you can change the software or use pieces of it in new
free programs, and that you know you can do these things.

  To protect your rights, we need to prevent others from denying you
these rights or asking you to surrender the rights.  Therefore, you have
certain responsibilities if you distribute copies of the software, or if
you modify it: responsibilities to respect the freedom of others.

  For example, if you distribute copies of such a program, whether
gratis or for a fee, you must pass on to the recipients the same
freedoms that you received.  You must make sure that they, too, receive
or can get the source code.  And you must show them these terms so they
know their rights.

  Developers that use the GNU GPL protect your rights with two steps:
(1) assert copyright on the software, and (2) offer you this License
giving you legal permission to copy, distribute and/or modify it.

  For the developers' and authors' protection, the GPL clearly explains
that there is no warranty for this free software.  For both users' and
authors' sake, the GPL requires that modified versions be marked as
changed, so that their problems will not be attributed erroneously to
authors of previous versions.

  Some devices are designed to deny users access to install or run
modified versions of the software inside them, although the manufacturer
can do so.  This is fundamentally incompatible with the aim of
protecting users' freedom to change the software.  The systematic
pattern of such abuse occurs in the area of products for individuals to
use, which is precisely where it is most unacceptable.  Therefore, we
have designed this version of the GPL to prohibit the practice for those
products.  If such problems arise substantially in other domains, we
stand ready to extend this provision to those domains in future versions
of the GPL, as needed to protect the freedom of users.

  Finally, every program is threatened constantly by software patents.
States should not allow patents to restrict development and use of
software on general-purpose computers, but in those that do, we wish to
avoid the special danger that patents applied to a free program could
make it effectively proprietary.  To prevent this, the GPL assures that
patents cannot be used to render the program non-free.

  The precise terms and conditions for copying, distribution and
modification follow.

                       TERMS AND CONDITIONS

  0. Definitions.

  "This License" refers to version 3 of the GNU General Public License.

  "Copyright" also means copyright-like laws that apply to other kinds of
works, such as semiconductor masks.

  "The Program" refers to any copyrightable work licensed under this
License.  Each licensee is addressed as "you".  "Licensees" and
"recipients" may be individuals or organizations.

  To "modify" a work means to copy from or adapt all or part of the work
in a fashion requiring copyright permission, other than the making of an
exact copy.  The resulting work is called a "modified version" of the
earlier work or a work "based on" the earlier work.

  A "covered work" means either the unmodified Program or a work based
on the Program.

  To "propagate" a work means to do anything with it that, without
permission, would make you directly or secondarily liable for
infringement under applicable copyright law, except executing it on a
computer or modifying a private copy.  Propagation includes copying,
distribution (with or without modification), making available to the
public, and in some countries other activities as well.

  To "convey" a work means any kind of propagation that enables other
parties to make or receive copies.  Mere interaction with a user through
a computer network, with no transfer of a copy, is not conveying.

  An interactive user interface displays "Appropriate Legal Notices"
to the extent that it includes a convenient and prominently visible
feature that (1) displays an appropriate copyright notice, and (2)
tells the user that there is no warranty for the work (except to the
extent that warranties are provided), that licensees may convey the
work under this License, and how to view a copy of this License.  If
the interface presents a list of user commands or options, such as a
menu, a prominent item in the list meets this criterion.

  1. Source Code.

  The "source code" for a work means the preferred form of the work
for making modifications to it.  "Object code" means any non-source
form of a work.

  A "Standard Interface" means an interface that either is an official
standard defined by a recognized standards body, or, in the case of
interfaces specified for a particular programming language, one that
is widely used among developers working in that language.

  The "System Libraries" of an executable work include anything, other
than the work as a whole, that (a) is included in the normal form of
packaging a Major Component, but which is not part of that Major
Component, and (b) serves only to enable use of the work with that
Major Component, or to implement a Standard Interface for which an
implementation is available to the public in source code form.  A
"Major Component", in this context, means a major essential component
(kernel, window system, and so on) of the specific operating system
(if any) on which the executable work runs, or a compiler used to
produce the work, or an object code interpreter used to run it.

  The "Corresponding Source" for a work in object code form means all
the source code needed to generate, install, and (for an executable
work) run the object code and to modify the work, including scripts to
control those activities.  However, it does not include the work's
System Libraries, or general-purpose tools or generally available free
programs which are used unmodified in performing those activities but
which are not part of the work.  For example, Corresponding Source
includes interface definition files associated with source files for
the work, and the source code for shared libraries and dynamically
linked subprograms that the work is specifically designed to require,
such as by intimate data communication or control flow between those
subprograms and other parts of the work.

  The Corresponding Source need not include anything that users
can regenerate automatically from other parts of the Corresponding
Source.

  The Corresponding Source for a work in source code form is that
same work.

  2. Basic Permissions.

  All rights granted under this License are granted for the term of
copyright on the Program, and are irrevocable provided the stated
conditions are met.  This License explicitly affirms your unlimited
permission to run the unmodified Program.  The output from running a
covered work is covered by this License only if the output, given its
content, constitutes a covered work.  This License acknowledges your
rights of fair use or other equivalent, as provided by copyright law.

  You may make, run and propagate covered works that you do not
convey, without conditions so long as your license otherwise remains
in force.  You may convey covered works to others for the sole purpose
of having them make modifications exclusively for you, or provide you
with facilities for running those works, provided that you comply with
the terms of this License in conveying all material for which you do
not control copyright.  Those thus making or running the covered works
for you must do so exclusively on your behalf, under your direction
and control, on terms that prohibit them from making any copies of
your copyrighted material outside their relationship with you.

  Conveying under any other circumstances is permitted solely under
the conditions stated below.  Sublicensing is not allowed; section 10
makes it unnecessary.

  3. Protecting Users' Legal Rights From Anti-Circumvention Law.

  No covered work shall be deemed part of an effective technological
measure under any applicable law fulfilling obligations under article
11 of the WIPO copyright treaty adopted on 20 December 1996, or
similar laws prohibiting or restricting circumvention of such
measures.

  When you convey a covered work, you waive any legal power to forbid
circumvention of technological measures to the extent such circumvention
is effected by exercising rights under this License with respect to
the covered work, and you disclaim any intention to limit operation or
modification of the work as a means of enforcing, against the work's
users, your or third parties' legal rights to forbid circumvention of
technological measures.

  4. Conveying Verbatim Copies.

  You may convey verbatim copies of the Program's source code as you
receive it, in any medium, provided that you conspicuously and
appropriately publish on each copy an appropriate copyright notice;
keep intact all notices stating that this License and any
non-permissive terms added in accord with section 7 apply to the code;
keep intact all notices of the absence of any warranty; and give all
recipients a copy of this License along with the Program.

  You may charge any price or no price for each copy that you convey,
and you may offer support or warranty protection for a fee.

  5. Conveying Modified Source Versions.

  You may convey a work based on the Program, or the modifications to
produce it from the Program, in the form of source code under the
terms of section 4, provided that you also meet all of these conditions:

    a) The work must carry prominent notices stating that you modified
    it, and giving a relevant date.

    b) The work must carry prominent notices stating that it is
    released under this License and any conditions added under section
    7.  This requirement modifies the requirement in section 4 to
    "keep intact all notices".

    c) You must license the entire work, as a whole, under this
    License to anyone who comes into possession of a copy.  This
    License will therefore apply, along with any applicable section 7
    additional terms, to the whole of the work, and all its parts,
    regardless of how they are packaged.  This License gives no
    permission to license the work in any other way, but it does not
    invalidate such permission if you have separately received it.

    d) If the work has interactive user interfaces, each must display
    Appropriate Legal Notices; however, if the Program has interactive
    interfaces that do not display Appropriate Legal Notices, your
    work need not make them do so.

  A compilation of a covered work with other separate and independent
works, which are not by their nature extensions of the covered work,
and which are not combined with it such as to form a larger program,
in or on a volume of a storage or distribution medium, is called an
"aggregate" if the compilation and its resulting copyright are not
used to limit the access or legal rights of the compilation's users
beyond what the individual works permit.  Inclusion of a covered work
in an aggregate does not cause this License to apply to the other
parts of the aggregate.

  6. Conveying Non-Source Forms.

  You may convey a covered work in object code form under the terms
of sections 4 and 5, provided that you also convey the
machine-readable Corresponding Source under the terms of this License,
in one of these ways:

    a) Convey the object code in, or embodied in, a physical product
    (including a physical distribution medium), accompanied by the
    Corresponding Source fixed on a durable physical medium
    customarily used for software interchange.

    b) Convey the object code in, or embodied in, a physical product
    (including a physical distribution medium), accompanied by a
    written offer, valid for at least three years and valid for as
    long as you offer spare parts or customer support for that product
    model, to give anyone who possesses the object code either (1) a
    copy of the Corresponding Source for all the software in the
    product that is covered by this License, on a durable physical
    medium customarily used for software interchange, for a price no
    more than your reasonable cost of physically performing this
    conveying of source, or (2) access to copy the
    Corresponding Source from a network server at no charge.

    c) Convey individual copies of the object code with a copy of the
    written offer to provide the Corresponding Source.  This
    alternative is allowed only occasionally and noncommercially, and
    only if you received the object code with such an offer, in accord
    with subsection 6b.

    d) Convey the object code by offering access from a designated
    place (gratis or for a charge), and offer equivalent access to the
    Corresponding Source in the same way through the same place at no
    further charge.  You need not require recipients to copy the
    Corresponding Source along with the object code.  If the place to
    copy the object code is a network server, the Corresponding Source
    may be on a different server (operated by you or a third party)
    that supports equivalent copying facilities, provided you maintain
    clear directions next to the object code saying where to find the
    Corresponding Source.  Regardless of what server hosts the
    Corresponding Source, you remain obligated to ensure that it is
    available for as long as needed to satisfy these requirements.

    e) Convey the object code using peer-to-peer transmission, provided
    you inform other peers where the object code and Corresponding
    Source of the work are being offered to the general public at no
    charge under subsection 6d.

  A separable portion of the object code, whose source code is excluded
from the Corresponding Source as a System Library, need not be
included in conveying the object code work.

  A "User Product" is either (1) a "consumer product", which means any
tangible personal property which is normally used for personal, family,
or household purposes, or (2) anything designed or sold for incorporation
into a dwelling.  In determining whether a product is a consumer product,
doubtful cases shall be resolved in favor of coverage.  For a particular
product received by a particular user, "normally used" refers to a
typical or common use of that class of product, regardless of the status
of the particular user or of the way in which the particular user
actually uses, or expects or is expected to use, the product.  A product
is a consumer product regardless of whether the product has substantial
commercial, industrial or non-consumer uses, unless such uses represent
the only significant mode of use of the product.

  "Installation Information" for a User Product means any methods,
procedures, authorization keys, or other information required to install
and execute modified versions of a covered work in that User Product from
a modified version of its Corresponding Source.  The information must
suffice to ensure that the continued functioning of the modified object
code is in no case prevented or interfered with solely because
modification has been made.

  If you convey an object code work under this section in, or with, or
specifically for use in, a User Product, and the conveying occurs as
part of a transaction in which the right of possession and use of the
User Product is transferred to the recipient in perpetuity or for a
fixed term (regardless of how the transaction is characterized), the
Corresponding Source conveyed under this section must be accompanied
by the Installation Information.  But this requirement does not apply
if neither you nor any third party retains the ability to install
modified object code on the User Product (for example, the work has
been installed in ROM).

  The requirement to provide Installation Information does not include a
requirement to continue to provide support service, warranty, or updates
for a work that has been modified or installed by the recipient, or for
the User Product in which it has been modified or installed.  Access to a
network may be denied when the modification itself materially and
adversely affects the operation of the network or violates the rules and
protocols for communication across the network.

  Corresponding Source conveyed, and Installation Information provided,
in accord with this section must be in a format that is publicly
documented (and with an implementation available to the public in
source code form), and must require no special password or key for
unpacking, reading or copying.

  7. Additional Terms.

  "Additional permissions" are terms that supplement the terms of this
License by making exceptions from one or more of its conditions.
Additional permissions that are applicable to the entire Program shall
be treated as though they were included in this License, to the extent
that they are valid under applicable law.  If additional permissions
apply only to part of the Program, that part may be used separately
under those permissions, but the entire Program remains governed by
this License without regard to the additional permissions.

  When you convey a copy of a covered work, you may at your option
remove any additional permissions from that copy, or from any part of
it.  (Additional permissions may be written to require their own
removal in certain cases when you modify the work.)  You may place
additional permissions on material, added by you to a covered work,
for which you have or can give appropriate copyright permission.

  Notwithstanding any other provision of this License, for material you
add to a covered work, you may (if authorized by the copyright holders of
that material) supplement the terms of this License with terms:

    a) Disclaiming warranty or limiting liability differently from the
    terms of sections 15 and 16 of this License; or

    b) Requiring preservation of specified reasonable legal notices or
    author attributions in that material or in the Appropriate Legal
    Notices displayed by works containing it; or

    c) Prohibiting misrepresentation of the origin of that material, or
    requiring that modified versions of such material be marked in
    reasonable ways as different from the original version; or

    d) Limiting the use for publicity purposes of names of licensors or
    authors of the material; or

    e) Declining to grant rights under trademark law for use of some
    trade names, trademarks, or service marks; or

    f) Requiring indemnification of licensors and authors of that
    material by anyone who conveys the material (or modified versions of
    it) with contractual assumptions of liability to the recipient, for
    any liability that these contractual assumptions directly impose on
    those licensors and authors.

  All other non-permissive additional terms are considered "further
restrictions" within the meaning of section 10.  If the Program as you
received it, or any part of it, contains a notice stating that it is
governed by this License along with a term that is a further
restriction, you may remove that term.  If a license document contains
a further restriction but permits relicensing or conveying under this
License, you may add to a covered work material governed by the terms
of that license document, provided that the further restriction does
not survive such relicensing or conveying.

  If you add terms to a covered work in accord with this section, you
must place, in the relevant source files, a statement of the
additional terms that apply to those files, or a notice indicating
where to find the applicable terms.

  Additional terms, permissive or non-permissive, may be stated in the
form of a separately written license, or stated as exceptions;
the above requirements apply either way.

  8. Termination.

  You may not propagate or modify a covered work except as expressly
provided under this License.  Any attempt otherwise to propagate or
modify it is void, and will automatically terminate your rights under
this License (including any patent licenses granted under the third
paragraph of section 11).

  However, if you cease all violation of this License, then your
license from a particular copyright holder is reinstated (a)
provisionally, unless and until the copyright holder explicitly and
finally terminates your license, and (b) permanently, if the copyright
holder fails to notify you of the violation by some reasonable means
prior to 60 days after the cessation.

  Moreover, your license from a particular copyright holder is
reinstated permanently if the copyright holder notifies you of the
violation by some reasonable means, this is the first time you have
received notice of violation of this License (for any work) from that
copyright holder, and you cure the violation prior to 30 days after
your receipt of the notice.

  Termination of your rights under this section does not terminate the
licenses of parties who have received copies or rights from you under
this License.  If your rights have been terminated and not permanently
reinstated, you do not qualify to receive new licenses for the same
material under section 10.

  9. Acceptance Not Required for Having Copies.

  You are not required to accept this License in order to receive or
run a copy of the Program.  Ancillary propagation of a covered work
occurring solely as a consequence of using peer-to-peer transmission
to receive a copy likewise does not require acceptance.  However,
nothing other than this License grants you permission to propagate or
modify any covered work.  These actions infringe copyright if you do
not accept this License.  Therefore, by modifying or propagating a
covered work, you indicate your acceptance of this License to do so.

  10. Automatic Licensing of Downstream Recipients.

  Each time you convey a covered work, the recipient automatically
receives a license from the original licensors, to run, modify and
propagate that work, subject to this License.  You are not responsible
for enforcing compliance by third parties with this License.

  An "entity transaction" is a transaction transferring control of an
organization, or substantially all assets of one, or subdividing an
organization, or merging organizations.  If propagation of a covered
work results from an entity transaction, each party to that
transaction who receives a copy of the work also receives whatever
licenses to the work the party's predecessor in interest had or could
give under the previous paragraph, plus a right to possession of the
Corresponding Source of the work from the predecessor in interest, if
the predecessor has it or can get it with reasonable efforts.

  You may not impose any further restrictions on the exercise of the
rights granted or affirmed under this License.  For example, you may
not impose a license fee, royalty, or other charge for exercise of
rights granted under this License, and you may not initiate litigation
(including a cross-claim or counterclaim in a lawsuit) alleging that
any patent claim is infringed by making, using, selling, offering for
sale, or importing the Program or any portion of it.

  11. Patents.

  A "contributor" is a copyright holder who authorizes use under this
License of the Program or a work on which the Program is based.  The
work thus licensed is called the contributor's "contributor version".

  A contributor's "essential patent claims" are all patent claims
owned or controlled by the contributor, whether already acquired or
hereafter acquired, that would be infringed by some manner, permitted
by this License, of making, using, or selling its contributor version,
but do not include claims that would be infringed only as a
consequence of further modification of the contributor version.  For
purposes of this definition, "control" includes the right to grant
patent sublicenses in a manner consistent with the requirements of
this License.

  Each contributor grants you a non-exclusive, worldwide, royalty-free
patent license under the contributor's essential patent claims, to
make, use, sell, offer for sale, import and otherwise run, modify and
propagate the contents of its contributor version.

  In the following three paragraphs, a "patent license" is any express
agreement or commitment, however denominated, not to enforce a patent
(such as an express permission to practice a patent or covenant not to
sue for patent infringement).  To "grant" such a patent license to a
party means to make such an agreement or commitment not to enforce a
patent against the party.

  If you convey a covered work, knowingly relying on a patent license,
and the Corresponding Source of the work is not available for anyone
to copy, free of charge and under the terms of this License, through a
publicly available network server or other readily accessible means,
then you must either (1) cause the Corresponding Source to be so
available, or (2) arrange to deprive yourself of the benefit of the
patent license for this particular work, or (3) arrange, in a manner
consistent with the requirements of this License, to extend the patent
license to downstream recipients.  "Knowingly relying" means you have
actual knowledge that, but for the patent license, your conveying the
covered work in a country, or your recipient's use of the covered work
in a country, would infringe one or more identifiable patents in that
country that you have reason to believe are valid.

  If, pursuant to or in connection with a single transaction or
arrangement, you convey, or propagate by procuring conveyance of, a
covered work, and grant a patent license to some of the parties
receiving the covered work authorizing them to use, propagate, modify
or convey a specific copy of the covered work, then the patent license
you grant is automatically extended to all recipients of the covered
work and works based on it.

  A patent license is "discriminatory" if it does not include within
the scope of its coverage, prohibits the exercise of, or is
conditioned on the non-exercise of one or more of the rights that are
specifically granted under this License.  You may not convey a covered
work if you are a party to an arrangement with a third party that is
in the business of distributing software, under which you make payment
to the third party based on the extent of your activity of conveying
the work, and under which the third party grants, to any of the
parties who would receive the covered work from you, a discriminatory
patent license (a) in connection with copies of the covered work
conveyed by you (or copies made from those copies), or (b) primarily
for and in connection with specific products or compilations that
contain the covered work, unless you entered into that arrangement,
or that patent license was granted, prior to 28 March 2007.

  Nothing in this License shall be construed as excluding or limiting
any implied license or other defenses to infringement that may
otherwise be available to you under applicable patent law.

  12. No Surrender of Others' Freedom.

  If conditions are imposed on you (whether by court order, agreement or
otherwise) that contradict the conditions of this License, they do not
excuse you from the conditions of this License.  If you cannot convey a
covered work so as to satisfy simultaneously your obligations under this
License and any other pertinent obligations, then as a consequence you may
not convey it at all.  For example, if you agree to terms that obligate you
to collect a royalty for further conveying from those to whom you convey
the Program, the only way you could satisfy both those terms and this
License would be to refrain entirely from conveying the Program.

  13. Use with the GNU Affero General Public License.

  Notwithstanding any other provision of this License, you have
permission to link or combine any covered work with a work licensed
under version 3 of the GNU Affero General Public License into a single
combined work, and to convey the resulting work.  The terms of this
License will continue to apply to the part which is the covered work,
but the special requirements of the GNU Affero General Public License,
section 13, concerning interaction through a network will apply to the
combination as such.

  14. Revised Versions of this License.

  The Free Software Foundation may publish revised and/or new versions of
the GNU General Public License from time to time.  Such new versions will
be similar in spirit to the present version, but may differ in detail to
address new problems or concerns.

  Each version is given a distinguishing version number.  If the
Program specifies that a certain numbered version of the GNU General
Public License "or any later version" applies to it, you have the
option of following the terms and conditions either of that numbered
version or of any later version published by the Free Software
Foundation.  If the Program does not specify a version number of the
GNU General Public License, you may choose any version ever published
by the Free Software Foundation.

  If the Program specifies that a proxy can decide which future
versions of the GNU General Public License can be used, that proxy's
public statement of acceptance of a version permanently authorizes you
to choose that version for the Program.

  Later license versions may give you additional or different
permissions.  However, no additional obligations are imposed on any
author or copyright holder as a result of your choosing to follow a
later version.

  15. Disclaimer of Warranty.

  THERE IS NO WARRANTY FOR THE PROGRAM, TO THE EXTENT PERMITTED BY
APPLICABLE LAW.  EXCEPT WHEN OTHERWISE STATED IN WRITING THE COPYRIGHT
HOLDERS AND/OR OTHER PARTIES PROVIDE THE PROGRAM "AS IS" WITHOUT WARRANTY
OF ANY KIND, EITHER EXPRESSED OR IMPLIED, INCLUDING, BUT NOT LIMITED TO,
THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
PURPOSE.  THE ENTIRE RISK AS TO THE QUALITY AND PERFORMANCE OF THE PROGRAM
IS WITH YOU.  SHOULD THE PROGRAM PROVE DEFECTIVE, YOU ASSUME THE COST OF
ALL NECESSARY SERVICING, REPAIR OR CORRECTION.

  16. Limitation of Liability.

  IN NO EVENT UNLESS REQUIRED BY APPLICABLE LAW OR AGREED TO IN WRITING
WILL ANY COPYRIGHT HOLDER, OR ANY OTHER PARTY WHO MODIFIES AND/OR CONVEYS
THE PROGRAM AS PERMITTED ABOVE, BE LIABLE TO YOU FOR DAMAGES, INCLUDING ANY
GENERAL, SPECIAL, INCIDENTAL OR CONSEQUENTIAL DAMAGES ARISING OUT OF THE
USE OR INABILITY TO USE THE PROGRAM (INCLUDING BUT NOT LIMITED TO LOSS OF
DATA OR DATA BEING RENDERED INACCURATE OR LOSSES SUSTAINED BY YOU OR THIRD
PARTIES OR A FAILURE OF THE PROGRAM TO OPERATE WITH ANY OTHER PROGRAMS),
EVEN IF SUCH HOLDER OR OTHER PARTY HAS BEEN ADVISED OF THE POSSIBILITY OF
SUCH DAMAGES.

  17. Interpretation of Sections 15 and 16.

  If the disclaimer of warranty and limitation of liability provided
above cannot be given local legal effect according to their terms,
reviewing courts shall apply local law that most closely approximates
an absolute waiver of all civil liability in connection with the
Program, unless a warranty or assumption of liability accompanies a
copy of the Program in return for a fee.

                     END OF TERMS AND CONDITIONS

            How to Apply These Terms to Your New Programs

  If you develop a new program, and you want it to be of the greatest
possible use to the public, the best way to achieve this is to make it
free software which everyone can redistribute and change under these terms.

  To do so, attach the following notices to the program.  It is safest
to attach them to the start of each source file to most effectively
state the exclusion of warranty; and each file should have at least
the "copyright" line and a pointer to where the full notice is found.

    <one line to give the program's name and a brief idea of what it does.>
    Copyright (C) <year>  <name of author>

    This program is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with this program.  If not, see <https://www.gnu.org/licenses/>.

Also add information on how to contact you by electronic and paper mail.

  If the program does terminal interaction, make it output a short
notice like this when it starts in an interactive mode:

    <program>  Copyright (C) <year>  <name of author>
    This program comes with ABSOLUTELY NO WARRANTY; for details type `show w'.
    This is free software, and you are welcome to redistribute it
    under certain conditions; type `show c' for details.

The hypothetical commands `show w' and `show c' should show the appropriate
parts of the General Public License.  Of course, your program's commands
might be different; for a GUI interface, you would use an "about box".

  You should also get your employer (if you work as a programmer) or school,
if any, to sign a "copyright disclaimer" for the program, if necessary.
For more information on this, and how to apply and follow the GNU GPL, see
<https://www.gnu.org/licenses/>.

  The GNU General Public License does not permit incorporating your program
into proprietary programs.  If your program is a subroutine library, you
may consider it more useful to permit linking proprietary applications with
the library.  If this is what you want to do, use the GNU Lesser General
Public License instead of this License.  But first, please read
<https://www.gnu.org/licenses/why-not-lgpl.html>.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
