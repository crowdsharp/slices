import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-dirichlet-divisor-average-n5/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-dirichlet-divisor-average-n5` — Analytic Number Theory · Dirichlet Divisor Problem):
    Dirichlet Hyperbola Mean Divisor-Count Constant D(5)/5 on [1, 5].
    Exact Dirichlet average divisor density D(5)/5 = 10/5 = 2, strictly sharpening the unrounded harmonic upper bound H_5 = 137/60. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (∑ n ∈ Finset.Icc 1 5, ((Nat.divisors n).card : ℝ)) ≤ C * (5 : ℝ)

theorem target_bound : target_pred (2) := by
  have h0 : (∑ d ∈ Finset.Icc (1 : ℕ) 0, (Nat.divisors d).card) = 0 := by
    rw [Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty]
  have h1 : (∑ d ∈ Finset.Icc (1 : ℕ) 1, (Nat.divisors d).card) = 1 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 0) (by decide), h0]
    decide
  have h2 : (∑ d ∈ Finset.Icc (1 : ℕ) 2, (Nat.divisors d).card) = 3 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 1) (by decide), h1]
    decide
  have h3 : (∑ d ∈ Finset.Icc (1 : ℕ) 3, (Nat.divisors d).card) = 5 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 2) (by decide), h2]
    decide
  have h4 : (∑ d ∈ Finset.Icc (1 : ℕ) 4, (Nat.divisors d).card) = 8 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 3) (by decide), h3]
    decide
  have h5 : (∑ d ∈ Finset.Icc (1 : ℕ) 5, (Nat.divisors d).card) = 10 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 4) (by decide), h4]
    decide
  constructor
  · norm_num
  · rw [← Nat.cast_sum, h5]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
