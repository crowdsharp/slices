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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-dirichlet-divisor-average-n11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-dirichlet-divisor-average-n11` — Analytic Number Theory · Dirichlet Divisor Problem):
    Dirichlet Hyperbola Mean Divisor-Count Constant D(11)/11 on [1, 11].
    Exact Dirichlet average divisor density D(11)/11 = 29/11 = 29/11, strictly sharpening the unrounded harmonic upper bound H_11 = 83711/27720. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (∑ n ∈ Finset.Icc 1 11, ((Nat.divisors n).card : ℝ)) ≤ C * (11 : ℝ)

theorem target_bound : target_pred (29/11) := by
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
  have h6 : (∑ d ∈ Finset.Icc (1 : ℕ) 6, (Nat.divisors d).card) = 14 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 5) (by decide), h5]
    decide
  have h7 : (∑ d ∈ Finset.Icc (1 : ℕ) 7, (Nat.divisors d).card) = 16 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by decide), h6]
    decide
  have h8 : (∑ d ∈ Finset.Icc (1 : ℕ) 8, (Nat.divisors d).card) = 20 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 7) (by decide), h7]
    decide
  have h9 : (∑ d ∈ Finset.Icc (1 : ℕ) 9, (Nat.divisors d).card) = 23 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 8) (by decide), h8]
    decide
  have h10 : (∑ d ∈ Finset.Icc (1 : ℕ) 10, (Nat.divisors d).card) = 27 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 9) (by decide), h9]
    decide
  have h11 : (∑ d ∈ Finset.Icc (1 : ℕ) 11, (Nat.divisors d).card) = 29 := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 10) (by decide), h10]
    decide
  constructor
  · norm_num
  · rw [← Nat.cast_sum, h11]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
