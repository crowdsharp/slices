import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-binomial-skew-variance-n5-p-1-3/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-binomial-skew-variance-n5-p-1-3` — Algebraic Combinatorics & Probability · Bernstein Polynomial Moments):
    Bernstein–Binomial Exact Centered Second Moment for n = 5, Bias p = 1/3.
    Exact Bernstein-polynomial / Binomial(5, 1/3) second central moment np(1−p) = 10/9, strictly below the uniform worst-case bound n/4 = 5/4. -/
def target_pred (C : ℝ) : Prop :=
  (∑ k ∈ Finset.range 6,
    ((k : ℝ) - (5 : ℝ) * ((1 : ℝ) / (3 : ℝ))) ^ 2 * (Nat.choose 5 k : ℝ) * (((1 : ℝ) / (3 : ℝ)) ^ k) * (((2 : ℝ) / (3 : ℝ)) ^ (5 - k))) ≤ C

theorem target_bound : target_pred (10/9) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
